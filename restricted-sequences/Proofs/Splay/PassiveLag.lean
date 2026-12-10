import Splay.RelaxedLag

/-! Only rows which perform a genuine match need bounded leftover positions.
Completely passive minimum retirements can expose any number of active roots. -/
namespace DequeSplay.Relaxed.Trace
variable {κ q : Nat}

def PaidWidth (H : Trace κ) (q : Nat) : Prop :=
  ∀t,t<H.n→H.pairs t≠[]→(H.atTime t).roots.length≤2*(H.pairs t).length+q+1

namespace PaidWidth
open Forest ScalarMatching Finset
noncomputable section
theorem shallow_depth {H : Trace κ} (paid : H.PaidWidth q) {u t p z} (uv : u≤H.n) (tv : t<H.n)
    (pair : (p,z)∈H.cutPairs u t) :
    (H.snapshotField u uv).depth t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)
      ≤2*(H.cutPairs u t).length+q+2 := by
  classical
  obtain ⟨ut,op,_⟩ := cutPair_geometry tv uv pair
  have st:=H.step t tv
  rw [op] at st
  obtain ⟨K,m,shape,_,members,_⟩:=st.next_pop.2
  have rows:=paid t tv (List.ne_nil_of_mem (mem_cutPairs.mp pair).2.1)
  rw [shape,members] at rows
  have defect : m.singles≤q := by
    simp only [Forest.roots,List.length_cons,m.physical_rowsize] at rows
    omega
  let paying := (H.snapshotField u uv).cone t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)
  let track := fun x=>decide (H.Follow u t x)
  let followed := m.before.roots.filter track
  have inclusion : paying.image (H.keyAt u) ⊆ followed.toFinset := by
    intro x v; obtain ⟨j,member,rfl⟩ := mem_image.mp v
    obtain ⟨fol,visible,lt⟩ := cone_member uv tv pair member
    rw [shape] at visible
    have old : H.keyAt u j∈m.before.roots := (List.mem_cons.mp visible).resolve_left (Nat.ne_of_gt lt)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨old,by simpa [track] using fol⟩)
  have bound := card_le_card inclusion
  rw [card_image_of_injective _ (H.key_strict u uv).injective] at bound
  have order := H.ordered t (by omega)
  rw [shape] at order
  have tail := (List.pairwise_append.mp (List.pairwise_cons.mp order).2).2.1
  have subtree : m.before.roots⊆(H.atTime t).roots := by rw [shape]; intro x m; simp [roots,m]
  have intv : Interval (fun x=>track x=true) m.before.roots := by
    intro x xm y ym z zm xy yz a b
    have := H.follow_between ut (by omega) xy yz (of_decide_eq_true a) (of_decide_eq_true b)
      (subtree xm) (subtree ym) (subtree zm)
    simpa [track] using this
  have residual := m.interval_count tail track intv
  have c : m.links.filter (fun a=>track a.1 && track a.2)=H.cutPairs u t := by
    simp [cutPairs,ut,members,track]
  rw [c] at residual
  change followed.length≤_ at residual
  exact bound.trans ((List.toFinset_card_le followed).trans (residual.trans (by omega)))

def batchAt (H : Trace κ) (paid : H.PaidWidth q) (u : Nat) (uv : u≤H.n) (t : ℕ) (tv : t<H.n) :
    Batch (H.snapshotField u uv) (q+4) t (H.cutPairs u t).length := by
  let B:=H.batchAt u uv t tv
  exact ⟨B.u,B.p,B.z,B.az,B.apart,B.low,B.pSeen,B.zSeen,B.moved,B.clean,fun i=>by
    let v:=(H.cutPairs u t)[i.val]
    have present : v∈H.cutPairs u t := List.getElem_mem ..
    have depth:=shallow_depth paid uv tv present
    change (H.snapshotField u uv).depth t (H.keyIndex u v.1 (mem_cutPairs.mp present).2.2.1.1)≤_ at depth ⊢
    have one : 1≤(H.cutPairs u t).length := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
    have scale:=Nat.mul_le_mul_left q one
    nlinarith⟩

def snapshotProgram (H : Trace κ) (paid : H.PaidWidth q) (u : Nat) (uv : u≤H.n) : Program (H.initialKeys u).length (q+4) where
  field := H.snapshotField u uv
  count t := if t<H.n then (H.cutPairs u t).length else 0
  batch t := by
    split <;> rename_i v
    · exact batchAt H paid u uv t v
    · exact Batch.empty _ _ _

private theorem range_sum (f : Nat→Nat) (n : Nat) :
    ((List.range n).map f).sum=∑i∈Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem cut_cost_le (H : Trace κ) (paid : H.PaidWidth q) (u : Nat) (uv : u≤H.n) :
    H.cutCost u≤200000*(q+4)*(H.atTime u).roots.length := by
  have bound := (snapshotProgram H paid u uv).linear (by omega) H.n
  unfold Program.cost at bound
  unfold cutCost
  rw [range_sum]
  calc
    _ = ∑i∈Finset.range H.n,(snapshotProgram H paid u uv).count i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [snapshotProgram,Finset.mem_range.mp hi]
    _ ≤ _ := bound

theorem true_lag_moment_of_snapshots (H : Trace κ) (paid : H.PaidWidth q) (receipts : Finset H.Receipt)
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
      exact injection.trans (atoms.trans (tar.trans (Nat.mul_le_mul_left B (paid u (Finset.mem_range.mp hu) has))))
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have all := Finset.sum_le_sum per
  rw [← Finset.mul_sum] at all
  have exactCost : (∑t∈rows,(H.pairs t).length)=H.cost := by
    simpa only [natRange,cost] using List.sum_toFinset (fun t=>(H.pairs t).length) (List.nodup_range (n := H.n))
  simp_rw [Nat.add_assoc (2*_) q 1] at all
  rw [Finset.sum_add_distrib,← Finset.mul_sum,exactCost] at all
  simpa [mass,rows,Finset.sum_const,nsmul_eq_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] using all

theorem actual_lag_linear (H : Trace κ) (paid : H.PaidWidth q) (receipts : Finset H.Receipt) :
    (∑ e∈receipts,e.trueLag) ≤ 200000*(q+4)*(2*H.cost+(q+1)*H.n) := by
  apply true_lag_moment_of_snapshots H paid receipts H.cutPairs (200000*(q+4))
  · intro e _ u row
    obtain ⟨_,early,late,z,won⟩ := e.lagRows_iff.mp row
    exact lag_pair_paid e early late won
  · intro u hu _
    exact cut_cost_le H paid u hu.le

theorem all_lags_linear (H : Trace κ) (paid : H.PaidWidth q) :
    (∑ e:H.Receipt,e.trueLag) ≤ 200000*(q+4)*(2*H.cost+(q+1)*H.n) :=
  actual_lag_linear H paid Finset.univ

end
end PaidWidth
end DequeSplay.Relaxed.Trace
