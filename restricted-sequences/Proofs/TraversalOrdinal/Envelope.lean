module
public import TraversalOrdinal.DoubleCompression
import all TraversalOrdinal.DoubleCompression
import all Solution.Ackermann

/-! The squared exponent absorbs fixed normalizations in a rectangular
Davenport--Schinzel estimate. Two successive envelope sizes still fit
inside one application of the MWYZ inverse Ackermann function. -/
@[expose] public section
namespace DequeTraversal.DiagonalPrune.MWYZ
open SplayTree Solution.Ackermann

noncomputable def envelope (n : ℕ) : ℕ := 2^((4+alpha0 (n+2))^2)
def envelopeCutoff : ℕ := 2^441

theorem envelope_mono : Monotone envelope := by
  intro n m h
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_left (invAck_mono (Nat.add_le_add_right h 2)) 4

theorem envelope_pos (n : ℕ) : 1≤envelope n := Nat.pow_pos (by decide)

private theorem envelope_input (n : ℕ) :
    envelope n+2≤2^((alpha0 n+5)^2+1) := by
  have shift:=invAck_shift n
  have upper : 4+alpha0 (n+2)≤alpha0 n+5:=by change alpha0 (n+2)≤alpha0 n+1 at shift;omega
  have pow:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_le_pow_left upper 2)
  have two : 2≤2^((alpha0 n+5)^2) := by
    have e:0<(alpha0 n+5)^2:=by positivity
    exact Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) e
  rw [Nat.pow_succ]
  unfold envelope
  omega

private theorem factor_dominated (k : ℕ) (h : 16≤k) : 2*(k+6)^2+8≤2^k := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction i with
  | zero => decide
  | succ i ih =>
    have step:2*(16+(i+1)+6)^2+8≤2*(2*(16+i+6)^2+8):=by nlinarith
    apply step.trans
    rw [show 16+(i+1)=(16+i)+1 by omega, Nat.pow_succ (n:=2) (m:=16+i), Nat.mul_comm (2^(16+i)) 2]
    exact Nat.mul_le_mul_left 2 ih

theorem envelope_double (n : ℕ) (large : envelopeCutoff≤alpha0 n) :
    envelope (envelope n)≤alpha0 n := by
  let a:=alpha0 n
  let b:=alpha0 (envelope n+2)
  change 2^((4+b)^2)≤a
  by_cases low:b≤17
  · have cap : (4+b)^2≤441:=Nat.pow_le_pow_left (show 4+b≤21 by omega) 2
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) cap) large
  let k:=b-2
  have hk:16≤k:=by dsimp [k];omega
  have bk:b=k+2:=by dsimp [k];omega
  have first:ackermann (k+1) 1<envelope n+2:=(invAck_spec (envelope n+2)).2.2 (k+1) (by omega)
    (by change k+1<b;omega)
  have tower:=Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) (ack_col1_double_exp k (by omega)))
    (col_exponential k (by omega))
  have outer:=Nat.lt_of_le_of_lt tower (Nat.lt_of_lt_of_le first (envelope_input n))
  have separation : 2^(2^k)<(a+5)^2+1 := by
    apply lt_of_not_ge;intro bad
    exact (not_le_of_gt outer) (Nat.pow_le_pow_right (by decide) bad)
  have margin:2*(4+b)^2+8≤2^k:=by
    simpa only [bk,show 4+(k+2)=k+6 by omega] using factor_dominated k hk
  by_contra! small
  let u:=2^((4+b)^2)
  have au:a<u:=small
  have upos:0<u:=Nat.pow_pos (by decide)
  have bound:(a+5)^2+1≤256*u^2:=by nlinarith
  have expand:256*u^2=2^(2*(4+b)^2+8):=by
    dsimp [u]
    rw [Nat.pow_add,Nat.mul_comm 2 ((4+b)^2),Nat.pow_mul]
    simp [Nat.mul_comm]
  rw [expand] at bound
  exact (not_le_of_gt separation) (bound.trans (Nat.pow_le_pow_right (by decide) margin))

noncomputable def matrixPrice (s n : Nat) := n+200*64^(alpha0 (4*s+1))*s

theorem matrixPrice_mono {a b c d : Nat} (ac : a≤c) (bd : b≤d) :
    matrixPrice a b ≤ matrixPrice c d := by
  apply Nat.add_le_add bd
  apply Nat.mul_le_mul _ ac
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by decide) (invAck_mono (by omega))

private theorem scaled_inverse (b : Nat) : alpha0 (4*(3*b)+1)≤alpha0 (b+2)+4 := by
  let k:=alpha0 (b+2)
  have orig : b+2≤ackermann k 1:=(invAck_spec (b+2)).2.1
  have kp:1≤k:=(invAck_spec (b+2)).1
  have a:=ack_col1_double k kp
  have c:=ack_col1_double (k+1) (by omega)
  have d:=ack_col1_double (k+2) (by omega)
  have e:=ack_col1_double (k+3) (by omega)
  change 2*ackermann (k+1) 1≤ackermann (k+2) 1 at c
  change 2*ackermann (k+2) 1≤ackermann (k+3) 1 at d
  change 2*ackermann (k+3) 1≤ackermann (k+4) 1 at e
  apply (invAck_galois _ (k+4) (by omega)).mpr
  omega

theorem matrix_width (b : Nat) :
    64^(alpha0 (4*(3*b)+1))≤256*envelope b := by
  have a:=scaled_inverse b
  let u:=alpha0 (b+2)
  have upper:6*alpha0 (4*(3*b)+1)≤8+(4+u)^2:=by change _≤u+4 at a;nlinarith
  have bound:=Nat.pow_le_pow_right (by decide : 0<2) upper
  rw [Nat.pow_add,Nat.pow_mul] at bound
  exact bound

def feeFor (cut : ℕ) : ℕ := 2^((5+cut)^2)

private theorem envelope_small_for (cut n : ℕ) (h : alpha0 n < cut) :
    envelope n ≤ feeFor cut := by
  have shift : alpha0 (n+2) ≤ alpha0 n+1 := invAck_shift n
  have u : 4+alpha0 (n+2) ≤ 5+cut := by omega
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left u 2)

attribute [irreducible] feeFor
def envelopeFee := feeFor envelopeCutoff

theorem envelope_small (n : ℕ) (h : alpha0 n < envelopeCutoff) : envelope n ≤ envelopeFee :=
  envelope_small_for envelopeCutoff n h

private theorem active_large {n : ℕ} (h : envelopeCutoff ≤ alpha0 n) : 4<n := by
  apply alpha0_large_rank
  have cmp : 2^13 ≤ 2^441 := Nat.pow_le_pow_right (by decide) (by decide)
  exact cmp.trans h

theorem envelope_descent (n : ℕ) (h : envelopeCutoff ≤ alpha0 n) : envelope n<n := by
  have step := envelope_double n h
  have big := active_large h
  have lt : alpha0 n<n := invAck_lt n (by omega)
  by_contra! no
  have rel := envelope_mono no
  omega

noncomputable def envelopeRank (n : ℕ) := alphaHierarchy 1 n+alphaHierarchy 1 (envelope n)

theorem envelopeRank_mono : Monotone envelopeRank := by
  intro a b h
  exact Nat.add_le_add (alpha_mono 0 h) (alpha_mono 0 (envelope_mono h))

theorem envelopeRank_le (n : ℕ) (h : envelopeCutoff ≤ alpha0 n) : envelopeRank n ≤ 2*alphaHierarchy 1 n := by
  have lower := alpha_mono 0 (Nat.le_of_lt (envelope_descent n h))
  change alphaHierarchy 1 (envelope n) ≤ alphaHierarchy 1 n at lower
  unfold envelopeRank;omega

theorem envelopeRank_drop (n : ℕ) (h : envelopeCutoff ≤ alpha0 n) : envelopeRank (envelope n)<envelopeRank n := by
  have big := active_large h
  have smaller : alpha0 n<n := invAck_lt n (by omega)
  have eq : alphaHierarchy 1 n = 1+alphaHierarchy 1 (alpha0 n) := by
    change starIterate alpha0 n=1+starIterate alpha0 (alpha0 n)
    rw [starIterate.eq_1];simp only [Nat.not_le_of_gt big,smaller,↓reduceIte,↓reduceDIte]
  have rel := alpha_mono 0 (envelope_double n h)
  change alphaHierarchy 1 (envelope (envelope n)) ≤ alphaHierarchy 1 (alpha0 n) at rel
  unfold envelopeRank;omega

#print axioms envelope_double
end DequeTraversal.DiagonalPrune.MWYZ
