module
public import TraversalDS.Recurrence

/-! A binary splitting estimate with a constant coefficient on names.
This initializes the first exponential row of the Ackermann table. -/
@[expose] public section
namespace TraversalDS.Matrix
open Classical Finset
noncomputable section
variable {β : Type} [LinearOrder β]

theorem trivial_area (M : Matrix β) : M.mass≤M.names.card*M.cols.card :=
  M.cover_mass (fun _ _=>Finset.card_le_card (Finset.filter_subset _ _))

theorem binary (j : Nat) (M : Matrix β) (size : M.cols.card≤2^j) :
    (M.Safe 4 → M.Tariff 16 (3*j)) ∧ (M.Safe 5 → M.Tariff 64 (4*j^2)) := by
  induction j generalizing M with
  | zero =>
    simp only [Nat.pow_zero] at size
    have u := Nat.le_trans M.trivial_area (Nat.mul_le_mul_left M.names.card size)
    rw [Nat.mul_one] at u
    constructor <;> intro _ <;> unfold Tariff <;> omega
  | succ j ih =>
    let w := 2^j
    let Q := M.uniform w
    have wp : 0<w := Nat.pow_pos (by decide)
    have cap : Q.labels.card≤2 := M.uniform_small_labels wp (by simpa [w,Nat.pow_succ,Nat.mul_comm] using size)
    have upper : Q.coarse.mass≤2*Q.globalNames.card+0 := by
      simpa using Nat.le_trans Q.coarse_trivial (Nat.mul_le_mul_right _ cap)
    constructor
    · intro safe
      apply Q.four safe 16 (3*j) 2 0 _ (fun i _=>(ih _ (M.uniform_cols wp i)).1 (Q.safe_local safe i))
        upper (by decide)
      simp only [Nat.mul_zero,Nat.add_zero];rw [Nat.mul_add,Nat.mul_one]
    · intro safe
      apply Q.five safe 64 (4*j^2) 16 (3*j) 2 0 _
        (fun i _=>(ih _ (M.uniform_cols wp i)).2 (Q.safe_local safe i))
        (fun i _=>(ih _ (M.uniform_cols wp i)).1 (Q.safe_start safe (by decide) i))
        (fun i _=>(ih _ (M.uniform_cols wp i)).1 (Q.safe_end safe (by decide) i))
        upper (by decide)
      simp only [Nat.mul_zero,Nat.add_zero]
      apply Nat.mul_le_mul_right
      nlinarith

#print axioms binary
end
end TraversalDS.Matrix
