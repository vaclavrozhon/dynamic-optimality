import Splay.RelaxedCohortRounds
import Splay.RelaxedStoredProgress
import Splay.RelaxedCutWeight

/-! A stored left resident that wins another capture before a later literal
encounter is on an earlier multiple-member round of its original physical
release. One actual acquisition date pays each such win. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open Forest
noncomputable section
open Classical

private theorem two_names {xs : List Nat} {a b : Nat} (ma : a∈xs) (mb : b∈xs) (lt : a<b) :
    2≤xs.length := by
  cases xs with
  | nil => simp at ma
  | cons x rest =>
    cases rest with
    | nil => simp at ma mb; omega
    | cons y ys => simp

/-- The entire unweighted physical pairing stream is allowed here, including
wins that later fail to persist. The row on which c was first made a child
and the row of the new observation are excluded explicitly. -/
theorem earlier_win_is_round {H : Trace κ} (o : H.ResidentObservation)
    {u y : Nat} (win : H.Capture u o.left.target y)
    (after : o.left.acquire<u) (prior : u<o.row) :
    let F:=track H o.left.donor o.left.valid (receipt_donor_pop o.left)
    u∈F.dates := by
  let p:=o.left.donor
  let F:=track H p o.left.valid (receipt_donor_pop o.left)
  have uv : u<H.n:=prior.trans o.row_lt_bound
  have cRoot:=((H.capture_path win).interior (H.ordered u uv.le)).1
  have released : p<u:=Nat.lt_of_not_ge (fun held=>o.left.hidden_while_held after held cRoot)
  have seen:=o.adjacent.interior (H.ordered _ o.leftLive.2.1)
  have kept (e:H.Receipt) (owner : e.donor=p) (res : e.residentAt o.row)
      (alive : e.target∈(H.atTime o.row).roots) : e.target∈F.members u := by
    have seed : e.target∈names H p p := by
      apply List.mem_map.mpr
      exact ⟨(e.acquire,e.target),owner ▸ receipt_mem e,rfl⟩
    have start : e.target∈F.members (p+1) := by rw [F.initial]; exact seed
    have life := H.live_before_death res.2.1 (root_mem alive)
    apply F.kept_of_clean (u:=p+1) (by omega) (by omega) uv.le (by omega) start
    intro t stem endT
    apply res.2.2 t (by omega) (by omega)
  have c:=kept _ rfl o.leftLive seen.1
  have z:=kept _ o.sameDonor.symm o.rightLive seen.2.1
  have start : p+1≤u := by omega
  have prod := (F.next u start uv).win_shrinks uv (F.placed u start uv.le) c z o.ordered win
  exact F.mem_dates.mpr ⟨uv,start,two_names c z o.ordered,
    ⟨(H.capture_installs uv win).1,o.left.target,c,cRoot⟩,prod⟩

/-- Even the set of all actual win dates, without testing eventual
persistence of the acquired edge, fits in the same preceding calendar. -/
theorem actual_win_dates_le_previous {H : Trace κ} (o : H.ResidentObservation)
    (cut : Nat) (held : o.left.acquire≤cut) :
    (((Finset.range H.n).filter (fun u=>cut<u ∧ u<o.row ∧ ∃y,H.Capture u o.left.target y)).card) ≤
      (((track H o.left.donor o.left.valid (receipt_donor_pop o.left)).dates.toFinset).filter
        (·<o.row)).card := by
  apply Finset.card_le_card
  intro u m
  obtain ⟨_,lo,hi,y,cap⟩:=Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    (earlier_win_is_round o cap (held.trans_lt lo) hi),hi⟩

/-- Cardinal window, on any concrete finite pool and every cut that
reaches the original acquisition. No upper bound on the cut is needed. -/
theorem stored_receipts_le_previous {H : Trace κ} (o : H.ResidentObservation)
    (U : Finset H.Receipt) (cut : Nat) (held : o.left.acquire≤cut) :
    ((U.filter (fun e=>e.donor=o.left.target ∧ cut<e.acquire ∧ e.acquire<o.row)).card) ≤
      (((track H o.left.donor o.left.valid (receipt_donor_pop o.left)).dates.toFinset).filter
        (·<o.row)).card := by
  apply Finset.card_le_card_of_injOn (f:=Trace.Receipt.acquire)
  · intro e m
    obtain ⟨_,don,lo,hi⟩:=Finset.mem_filter.mp m
    have cap := e.pair
    rw [don] at cap
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (earlier_win_is_round o cap (held.trans_lt lo) hi),hi⟩
  · intro a ma b mb eq
    have owner:=(Finset.mem_filter.mp ma).2.1.trans (Finset.mem_filter.mp mb).2.1.symm
    exact a.equal_of_acquire b owner eq

end
end DequeSplay.Relaxed.Cohort
