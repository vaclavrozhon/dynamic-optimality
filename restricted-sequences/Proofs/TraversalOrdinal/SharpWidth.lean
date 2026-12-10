module
public import TraversalDS.FiveSharp
public import TraversalDS.PhysicalMatrix
public import TraversalOrdinal.Envelope
import all TraversalOrdinal.Envelope
import all Solution.Ackermann

/-! Sharp order-five extremal matrix price and its normalization at
the number of actual fork-neighbor source rows. -/
@[expose] public section
namespace DequeTraversal.DiagonalPrune.MWYZ
open SplayTree Solution.Ackermann

noncomputable def sharpMatrixPrice (r m : Nat) := m+4100*2^alpha0 (4*r+1)*r

theorem sharpMatrixPrice_mono {a b c d : Nat} (ac : a≤c) (bd : b≤d) :
    sharpMatrixPrice a b ≤ sharpMatrixPrice c d := by
  apply Nat.add_le_add bd
  apply Nat.mul_le_mul _ ac
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by decide) (invAck_mono (by omega))

theorem sharp_lists : ∀rows cols : List Int,∀es : List (Int×Int),es.Nodup→
    (∀p,p∈es→p.1∈rows ∧ p.2∈cols)→
    (∀x y a b c d e : Int,x<y→a<b→b<c→c<d→d<e→
      (y,a)∈es→(x,b)∈es→(y,c)∈es→(x,d)∈es→(y,e)∈es→False)→
    es.length ≤ sharpMatrixPrice rows.length cols.length :=
  TraversalDS.lists_bound sharpMatrixPrice (fun _ _ _ _ ac bd=>sharpMatrixPrice_mono ac bd)
    (fun M h=>M.sharp_rectangle h)

theorem sharp_width (b : Nat) : 2^alpha0 (4*(3*b)+1) ≤ 4*sparseWidth b := by
  let a := alpha0 (b+2)
  have ex := Nat.pow_le_pow_right (by decide : 0<2) (scaled_inverse b)
  have unit : 1≤2+a := by omega
  have price := Nat.mul_le_mul_right (2^(2+a)) unit
  change 2^alpha0 (4*(3*b)+1) ≤ 4*((2+a)*2^(2+a))
  calc
    _ ≤ 2^(a+4) := ex
    _ = 4*(2^(2+a)) := by rw [show a+4=2+(2+a) by omega,pow_add];rfl
    _ ≤ 4*((2+a)*2^(2+a)) := Nat.mul_le_mul_left _ (by simpa using price)

#print axioms sharp_width
end DequeTraversal.DiagonalPrune.MWYZ
