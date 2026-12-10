import SplaySplit.PerturbedUpperBand

/-! The lower cutoff around a final surviving center is determined by
the actual deleted pivots. This gives a proper arm after the first
source in the fixed lower half, without any last-foreign-visit phase. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def lowerCut (base center : Nat) (s : Fin (n + 1)) : Nat :=
  max base ((univ.filter (fun j : Fin n => j.val < s.val ∧ H.query j < center)).sup
    (fun j => H.query j + 1))

theorem lowerCut_le {base center cap : Nat} {s : Fin (n + 1)} :
    H.lowerCut base center s ≤ cap ↔ base ≤ cap ∧
      ∀ j : Fin n, j.val < s.val → H.query j < center → H.query j + 1 ≤ cap := by
  simp [lowerCut, max_le_iff, Finset.sup_le_iff]

theorem lowerCut_base (base center : Nat) (s : Fin (n + 1)) :
    base ≤ H.lowerCut base center s := le_max_left _ _

theorem lowerCut_mono (base center : Nat) : Monotone (H.lowerCut base center) := by
  intro s t st
  apply H.lowerCut_le.2
  refine ⟨H.lowerCut_base base center t, ?_⟩
  intro j js jc
  exact (H.lowerCut_le.1 (le_refl (H.lowerCut base center t))).2 j (js.trans_le st) jc

theorem lowerCut_zero (base center : Nat) : H.lowerCut base center 0 = base := by
  apply le_antisymm
  · exact H.lowerCut_le.2 ⟨le_rfl, by intro j old; simpa using old⟩
  · exact H.lowerCut_base base center 0

theorem lowerCut_succ (base center : Nat) (i : Fin n) :
    H.lowerCut base center i.succ =
      if H.query i < center then max (H.lowerCut base center i.castSucc) (H.query i + 1)
        else H.lowerCut base center i.castSucc := by
  have old := H.lowerCut_le.1 (le_refl (H.lowerCut base center i.castSucc))
  have growth := H.lowerCut_mono base center (show i.castSucc ≤ i.succ from Nat.le_succ _)
  by_cases low : H.query i < center
  · rw [ite_eq_left low]
    apply le_antisymm
    · apply H.lowerCut_le.2
      refine ⟨old.1.trans (le_max_left _ _), ?_⟩
      intro j ji jc
      by_cases same : j = i
      · subst j
        exact le_max_right _ _
      · have past : j.val < i.val := by
          have neq : j.val ≠ i.val := fun eq => same (Fin.ext eq)
          change j.val < i.val + 1 at ji
          omega
        exact (old.2 j past jc).trans (le_max_left _ _)
    · apply max_le growth
      exact (H.lowerCut_le.1 (le_refl (H.lowerCut base center i.succ))).2 i (Nat.lt_succ_self _) low
  · rw [ite_eq_right low]
    apply le_antisymm _ growth
    apply H.lowerCut_le.2
    refine ⟨old.1, ?_⟩
    intro j ji jc
    have different : j ≠ i := by intro same; subst j; exact low jc
    have past : j.val < i.val := by
      have neq : j.val ≠ i.val := fun eq => different (Fin.ext eq)
      change j.val < i.val + 1 at ji
      omega
    exact old.2 j past jc

theorem lowerCut_center {base center : Nat} (range : base ≤ center) (s : Fin (n + 1)) :
    H.lowerCut base center s ≤ center := by
  apply H.lowerCut_le.2
  exact ⟨range, fun j _ low => by omega⟩

theorem below_center_separator {center y : Nat} {j : Fin n} {s : Fin (n + 1)}
    (alive : center ∈ H.tree s) (old : j.val < s.val) (low : H.query j < center)
    (member : y ∈ H.tree s) : H.query j < y := by
  rcases H.old_cut j s old with below | above
  · have impossible := below _ alive
    omega
  · exact above _ member

theorem lowerCut_live {base center y : Nat} {s : Fin (n + 1)}
    (alive : center ∈ H.tree s) (member : y ∈ H.tree s) (lower : base ≤ y) :
    H.lowerCut base center s ≤ y := by
  exact H.lowerCut_le.2 ⟨lower, fun j old low =>
    H.below_center_separator alive old low member⟩

theorem fixed_lower_hits {base center : Nat} (i : Fin n)
    (alive : center ∈ H.tree i.castSucc) :
    H.rowHits i (H.lowerCut base center i.castSucc) center = H.rowHits i base center := by
  apply List.filter_congr
  intro y seen
  simp only [inRange, decide_eq_decide]
  have baseBound := H.lowerCut_base base center i.castSucc
  exact ⟨fun ⟨lower, upper⟩ => ⟨baseBound.trans lower, upper⟩,
    fun ⟨lower, upper⟩ => ⟨H.lowerCut_live alive (visited_mem seen) lower, upper⟩⟩

theorem center_not_queried {center : Nat} (last : center ∈ H.tree (Fin.last n)) (i : Fin n) :
    H.query i ≠ center := by
  have member := H.keys_antitone center (Fin.le_last i.succ) last
  rcases H.old_cut i i.succ (Nat.lt_succ_self _) with below | above
  · have strict := below _ member
    omega
  · have strict := above _ member
    omega

/-- Restricting to the moving lower cutoff changes no actual hit,
so it also changes no ownership of an actual extra-single key. -/
theorem fixed_lower_fee {base center : Nat} (i : Fin n)
    (alive : center ∈ H.tree i.castSucc) :
    H.singleFee i (H.lowerCut base center i.castSucc) center = H.singleFee i base center := by
  unfold singleFee
  rw [H.fixed_lower_hits i alive]

/-- Once a source in the lower half has appeared, the current component
cannot contain any further source below the running cutoff. -/
theorem lower_proper {base center : Nat} (range : base ≤ center)
    (last : center ∈ H.tree (Fin.last n)) (s : Fin n)
    (entry : base ≤ H.query s) (entryLow : H.query s < center) :
    ProperBand H (H.lowerCut base center) center s.castSucc (Fin.last n) := by
  have alive (t : Fin (n + 1)) : center ∈ H.tree t :=
    H.keys_antitone center (Fin.le_last t) last
  have noLow (i : Fin n) (time : s.val ≤ i.val) : ¬H.query i < H.lowerCut base center i.castSucc := by
    by_cases same : i = s
    · subst i
      exact not_lt_of_ge (H.lowerCut_live (alive s.castSucc) (H.present s) entry)
    · have earlier : s.val < i.val := by
        have different : s.val ≠ i.val := fun eq => same (Fin.ext eq.symm)
        omega
      have afterEntry := H.below_center_separator (alive i.castSucc) earlier entryLow (H.present i)
      exact not_lt_of_ge (H.lowerCut_live (alive i.castSucc) (H.present i) (by omega))
  refine ⟨Fin.le_last _, fun i _ => H.lowerCut_center range i.castSucc, ?_, ?_, ?_, ?_⟩
  · intro i im low
    exact (noLow i (during_mem.1 im).1 low).elim
  · intro i im exterior
    rcases exterior with low | high
    · exact (noLow i (during_mem.1 im).1 low).elim
    · rw [H.lowerCut_succ, ite_eq_right (by omega)]
  · intro i _ lower upper
    have low : H.query i < center := lt_of_le_of_ne upper (H.center_not_queried last i)
    rw [H.lowerCut_succ, ite_eq_left low, max_eq_right (lower.trans (Nat.le_succ _))]
  · intro i im
    apply H.keepsBand_of_survivor i _ (alive i.succ) (H.lowerCut_center range i.succ) le_rfl
    by_cases low : H.query i < center
    · left
      rw [H.lowerCut_succ, ite_eq_left low]
      exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    · exact .inr (lt_of_le_of_ne (Nat.le_of_not_gt low) (H.center_not_queried last i).symm)

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.lowerCut_succ
#print axioms SplaySplit.Perturbed.BranchTrace.fixed_lower_hits
#print axioms SplaySplit.Perturbed.BranchTrace.lower_proper

#print axioms SplaySplit.Perturbed.BranchTrace.fixed_lower_fee
