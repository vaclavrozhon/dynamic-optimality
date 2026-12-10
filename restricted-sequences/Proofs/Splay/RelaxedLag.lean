import Splay.RelaxedSnapshotLinear

/-! Incidence receipts between the actual far date and a later acquisition.
One extra singleton per deletion is charged once per snapshot, and the
entire true source length is charged only on dates with genuine pairs. -/
namespace DequeSplay.Relaxed.Trace
open Forest
variable {q : Nat}
/-- Each real earlier acquisition or visit by the same donor after the
receipt's stamp is paid by both endpoints in the literal cut snapshot. -/
theorem lag_pair_of_visit {H : Trace q} (e : H.Receipt) {u} (old : e.date<u)
    (later : u<e.acquire) (owner : e.donor∈(H.atTime u).roots) :
    (e.donor,e.target)∈H.cutPairs u e.acquire := by
  have before := e.before; have valid := e.valid
  have xy := e.target_after
  obtain ⟨pr,zr,_,_⟩ := (H.capture_path e.pair).interior (H.ordered e.acquire (by omega))
  obtain ⟨prior,event,noNew⟩ := e.tagOnCapture
  have global := (H.step e.date (by omega)).root_after event
  have live := H.survives_until (by omega : e.date+1≤u) (by omega) (global_live global) (by omega)
  have noZ : ∀ s, u ≤ s → s < e.acquire → ¬(H.op s).Far e.target :=
    fun s lo stop hit=>noNew s (by omega) stop (.inr hit)
  have zearly := H.earlier_visible (by omega : u≤e.acquire) (by omega) (Nat.le_of_lt before) xy owner live noZ zr
  refine mem_cutPairs.mpr ⟨by omega,e.pair,⟨owner,?_⟩,⟨zearly,noZ⟩⟩
  intro s lu sv refreshed
  have pglobal := (H.step s (by omega)).root_after (Or.inr refreshed)
  obtain ⟨f,prior,stop,found⟩ := H.global_witness (by omega : s+1≤e.acquire) (by omega) pglobal
    (by omega) xy zr
  exact noZ f (by omega) stop found

theorem lag_pair_paid {H : Trace q} (e : H.Receipt) {u z} (old : e.date<u)
    (later : u<e.acquire) (other : H.Capture u e.donor z) :
    (e.donor,e.target)∈H.cutPairs u e.acquire :=
  lag_pair_of_visit e old later ((H.capture_path other).interior
    (H.ordered u (by have := e.before; have := e.valid; omega))).1

/-- Filtering any strictly acquisition-ordered physical row, including the
full persistent-child list, is dominated by the earlier genuine donor dates. -/
theorem Receipt.row_lag_le {H : Trace q} (e : H.Receipt) (row : List H.Receipt)
    (owner : ∀ a∈row,a.donor=e.donor)
    (order : row.Pairwise (fun x y=>x.acquire<y.acquire)) :
    (row.filter (fun a=>decide (e.date<a.acquire ∧ a.acquire<e.acquire))).length ≤ e.trueLag := by
  classical
  let keep := row.filter (fun a=>decide (e.date<a.acquire ∧ a.acquire<e.acquire))
  have sorted := order.filter (fun a=>decide (e.date<a.acquire ∧ a.acquire<e.acquire))
  have unique : (keep.map Receipt.acquire).Nodup := List.pairwise_map.mpr
    (sorted.imp (fun lt=>Nat.ne_of_lt lt))
  have subset : (keep.map Receipt.acquire).toFinset ⊆ e.lagRows := by
    intro u hu
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨ar,test⟩ := List.mem_filter.mp am
    have ⟨date,last⟩ := of_decide_eq_true test
    exact e.lagRows_iff.mpr ⟨lt_trans a.before a.valid,date,last,a.target,(owner a ar) ▸ a.pair⟩
  have bill := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup unique,List.length_map] at bill
  exact bill

theorem paths_at_pair_rows (H : Trace q) (u : Nat) (uv : u<H.n) (occurs : H.pairs u≠[]) :
    (H.atTime u).roots.length≤2*(H.pairs u).length+q+1 := by
  have step:=H.step u uv
  generalize A : H.atTime u=a at *
  generalize O : H.op u=op at *
  generalize E : H.pairs u=es at *
  generalize B : H.atTime (u+1)=b at *
  cases step with
  | push | pushMax | shift => contradiction
  | pop kids m bound => simp [Forest.roots,m.physical_rowsize];omega

/-- Uniform first-moment theorem with the finite single-cut tariff as its
two inputs. At fixed u,t the map sends every billed receipt to its own
literal pair on t, hence distinct receipts pay distinct positions. -/
theorem true_lag_moment_of_snapshots (H : Trace q) (receipts : Finset H.Receipt)
    (pairsAtCut : ℕ → ℕ → List (ℕ × ℕ)) (B : ℕ)
    (visible : ∀e∈receipts, ∀ u∈e.lagRows, (e.donor,e.target)∈pairsAtCut u e.acquire)
    (tariff : ∀u<H.n,H.pairs u ≠ [] →
      ((List.range H.n).map (fun t=>(pairsAtCut u t).length)).sum ≤ B*(H.atTime u).roots.length) :
    (∑ e∈receipts,e.trueLag) ≤ B*(2*H.cost+(q+1)*H.n) := by
  classical
  let rows := Finset.range H.n
  let used (u : ℕ) := receipts.filter (fun e=>u∈e.lagRows)
  have natRange : (List.range H.n).toFinset=rows := by ext u; simp [rows]
  have shift (e : H.Receipt) : (∑u∈rows, if u∈e.lagRows then 1 else 0) = e.trueLag := by
    rw [← Finset.sum_filter]
    have eq : rows.filter (fun u=>u∈e.lagRows)=e.lagRows := by
      ext u
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((e.lagRows_iff.mp h).1),h⟩⟩
    simp [eq,Receipt.trueLag]
  have mass : (∑ e∈receipts,e.trueLag) = ∑u∈rows,(used u).card := by
    calc
      _ = ∑e∈receipts,∑u∈rows,if u∈e.lagRows then 1 else 0 := Finset.sum_congr rfl (fun e _=>(shift e).symm)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        simp [used]
  have per (u : ℕ) (hu : u∈rows) : (used u).card ≤ B*(2*(H.pairs u).length+q+1) := by
    by_cases ne : (used u).Nonempty
    · obtain ⟨e,he⟩ := ne
      obtain ⟨_,_,_,z,k⟩ := e.lagRows_iff.mp (Finset.mem_filter.mp he).2
      have has : H.pairs u ≠ [] := List.ne_nil_of_mem k
      let target := rows.sigma (fun t=>(pairsAtCut u t).toFinset)
      have injection := Finset.card_le_card_of_injOn (s := used u) (t := target) Receipt.pairCode (by
        intro d hd
        obtain ⟨dr,tick⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (lt_trans d.before d.valid),
          List.mem_toFinset.mpr (visible d dr u tick)⟩) (by
        intro a _ b _ eq
        exact Receipt.pairCode_inj H eq)
      have atoms : target.card ≤ ∑t∈rows,(pairsAtCut u t).length := by
        rw [Finset.card_sigma]
        exact Finset.sum_le_sum (fun t _ => List.toFinset_card_le _)
      have tar := tariff u (Finset.mem_range.mp hu) has
      have identical : (∑t∈rows,(pairsAtCut u t).length) =
          ((List.range H.n).map (fun t=>(pairsAtCut u t).length)).sum := by
        simpa only [natRange] using List.sum_toFinset (fun t=>(pairsAtCut u t).length) (List.nodup_range (n := H.n))
      rw [← identical] at tar
      exact injection.trans (atoms.trans (tar.trans (Nat.mul_le_mul_left B (paths_at_pair_rows H u (Finset.mem_range.mp hu) has))))
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have all := Finset.sum_le_sum per
  rw [← Finset.mul_sum] at all
  have exactCost : (∑t∈rows,(H.pairs t).length)=H.cost := by
    simpa only [natRange,cost] using List.sum_toFinset (fun t=>(H.pairs t).length) (List.nodup_range (n := H.n))
  simp_rw [Nat.add_assoc (2*_) q 1] at all
  rw [Finset.sum_add_distrib,← Finset.mul_sum,exactCost] at all
  simpa [mass,rows,Finset.sum_const,nsmul_eq_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] using all

theorem actual_lag_linear (H : Trace q) (receipts : Finset H.Receipt) :
    (∑ e∈receipts,e.trueLag) ≤ 200000*(q+4)*(2*H.cost+(q+1)*H.n) := by
  apply true_lag_moment_of_snapshots H receipts H.cutPairs (200000*(q+4))
  · intro e _ u row
    obtain ⟨_,early,late,z,won⟩ := e.lagRows_iff.mp row
    exact lag_pair_paid e early late won
  · intro u hu _
    exact H.cut_cost_le u hu.le

theorem all_lags_linear (H : Trace q) :
    (∑ e:H.Receipt,e.trueLag) ≤ 200000*(q+4)*(2*H.cost+(q+1)*H.n) :=
  actual_lag_linear H Finset.univ

end DequeSplay.Relaxed.Trace
