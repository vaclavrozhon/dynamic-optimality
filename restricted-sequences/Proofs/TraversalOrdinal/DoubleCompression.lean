module
import all Solution.Ackermann
public import TraversalOrdinal.MWYZPruning

/-! Compress the order-five sparse cost to a single MWYZ alpha-star
row. The explicit cutoff constrains the inverse value, not the key
population. Two spatial thresholds consume one genuine alpha iteration. -/
@[expose] public section
namespace DequeTraversal.DiagonalPrune.MWYZ
open SplayTree Solution.Ackermann

noncomputable def sparseWidth (n : ℕ) : ℕ :=
  (2+alpha0 (n+2))*2^(2+alpha0 (n+2))

theorem sparseWidth_mono : Monotone sparseWidth := by
  intro n m le
  have h : 2+alpha0 (n+2) ≤ 2+alpha0 (m+2) := Nat.add_le_add_left
    (invAck_mono (Nat.add_le_add_right le 2)) 2
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) h)

theorem sparseWidth_pos (n : ℕ) : 1≤ sparseWidth n :=
  Nat.mul_pos (by omega) (Nat.pow_pos (by decide))

private theorem col_exponential (k : ℕ) (large : 2≤k) :
    2^(ackermann k 1)≤ackermann (k+1) 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  let u := ackermann (2+j) 1
  have pos : 1≤u := le_trans (by decide : 1≤2) (by simpa [u] using ack_ge_two_mul (2+j) 1 (by decide))
  calc
    _ = ackermann 1 u := rfl
    _ ≤ ackermann (1+j) u := ack_mono_i u pos (by omega)
    _ = ackermann (2+j) 2 := by
      have h := ack_step_succ (i:=1+j) (j:=1) (by omega) (by decide)
      simpa [u,show 1+j+1=2+j by omega] using h.symm
    _ = _ := (ack_step_col1 (i:=2+j) (by omega)).symm

private theorem exponent_upper (n : ℕ) :
    sparseWidth n+2 ≤ 2^(2*alpha0 n+7) := by
  let t := 2+alpha0 (n+2)
  have shift : alpha0 (n+2) ≤ alpha0 n+1 := invAck_shift n
  have tt : t≤alpha0 n+3 := by dsimp [t];omega
  have grow := Nat.mul_le_mul_right (2^t) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=t)))
  rw [←Nat.pow_add] at grow
  have two : 2≤2^(t+t) := by
    have l : 1≤t+t := by dsimp [t];omega
    exact Nat.pow_le_pow_right (by decide : 0<2) l
  have bump : 2^(t+t)+2≤2^(t+t+1) := by rw [Nat.pow_succ];omega
  change t*2^t+2≤_
  exact Nat.le_trans (Nat.add_le_add_right grow _) (Nat.le_trans bump
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem linear_pow : ∀k:ℕ,6≤k→2*(k+2)+8≤2^k := by
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 6+(j+1)=6+j+1 by omega,Nat.pow_succ]
    omega

theorem sparseWidth_double (n : ℕ) (large : 8192≤alpha0 n) :
    sparseWidth (sparseWidth n) ≤ alpha0 n := by
  let a := alpha0 n
  let b := alpha0 (sparseWidth n+2)
  change (2+b)*2^(2+b)≤a
  by_cases low : b≤7
  · have u := Nat.mul_le_mul (show 2+b≤9 by omega) (Nat.pow_le_pow_right (by decide :0<2) (show 2+b≤9 by omega))
    exact Nat.le_trans u (Nat.le_trans (by decide : 9*2^9≤8192) large)
  let k := b-2
  have hk : 6≤k := by dsimp [k];omega
  have bk : b=k+2 := by dsimp [k];omega
  have first := (invAck_spec (sparseWidth n+2)).2.2 (k+1) (by omega) (by change k+1<b;omega)
  have tower := Nat.le_trans
    (Nat.pow_le_pow_right (by decide :0<2) (ack_col1_double_exp k (by omega)))
    (col_exponential k (by omega))
  have lt := Nat.lt_of_le_of_lt tower (Nat.lt_of_lt_of_le first (exponent_upper n))
  have c : 2^(2^k)<2*a+7 := by
    apply lt_of_not_ge;intro no
    have rev := Nat.pow_le_pow_right (by decide :0<2) no
    exact (not_le_of_gt lt) rev
  have fm : 2*b+8≤2^k := by simpa only [bk] using linear_pow k hk
  have v := Nat.pow_le_pow_right (by decide : 0<2) fm
  have e : 2^(2*b+8)=16*2^(2*b+4) := by
    rw [show 2*b+8=4+(2*b+4) by omega,Nat.pow_add]
  rw [e] at v
  have positive := Nat.pow_pos (a:=2) (n:=2*b+4) (by decide)
  have small : 2^(2*b+4)≤a := by omega
  have q := Nat.mul_le_mul_right (2^(2+b)) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=2+b)))
  rw [←Nat.pow_add,show 2+b+(2+b)=2*b+4 by omega] at q
  exact q.trans small

theorem alpha0_large_rank (n : ℕ) (big : 8192≤alpha0 n) : 4<n := by
  apply lt_of_not_ge
  intro h
  have z : alpha0 n ≤ alpha0 4 := invAck_mono h
  have trivial : alpha0 4≤2 := (invAck_galois 4 2 (by decide)).2 (by decide)
  omega

theorem sparseWidth_descent (n : ℕ) (big : 8192≤alpha0 n) : sparseWidth n<n := by
  have two := sparseWidth_double n big
  have cut := alpha0_large_rank n big
  have lt : alpha0 n<n := invAck_lt n (by omega)
  apply lt_of_not_ge;intro contra
  have h := sparseWidth_mono contra
  omega

def smallWidthFee := 8195*2^8195

theorem sparseWidth_small (n : ℕ) (small : alpha0 n<8192) : sparseWidth n≤ smallWidthFee := by
  have h : alpha0 (n+2)≤alpha0 n+1 := invAck_shift n
  have le : 2+alpha0 (n+2)≤8195 := by omega
  exact Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide : 0<2) le)

noncomputable def doubleRank (n : ℕ) : ℕ := alphaHierarchy 1 n+alphaHierarchy 1 (sparseWidth n)

theorem doubleRank_mono : Monotone doubleRank := by
  intro a b h
  exact Nat.add_le_add (alpha_mono 0 h) (alpha_mono 0 (sparseWidth_mono h))

theorem doubleRank_drop (n : ℕ) (big : 8192≤alpha0 n) : doubleRank (sparseWidth n)<doubleRank n := by
  have cut := alpha0_large_rank n big
  have lt : alpha0 n<n := invAck_lt n (by omega)
  have q : alphaHierarchy 1 n=1+alphaHierarchy 1 (alpha0 n) := by
    change starIterate alpha0 n=1+starIterate alpha0 (alpha0 n)
    rw [starIterate.eq_1];simp only [Nat.not_le_of_gt cut,lt,↓reduceIte,↓reduceDIte]
  have two := alpha_mono 0 (sparseWidth_double n big)
  change alphaHierarchy 1 (sparseWidth (sparseWidth n)) ≤ alphaHierarchy 1 (alpha0 n) at two
  unfold doubleRank;omega

theorem doubleRank_le (n : ℕ) (big : 8192≤alpha0 n) : doubleRank n≤2*alphaHierarchy 1 n := by
  have h := alpha_mono 0 (Nat.le_of_lt (sparseWidth_descent n big))
  change alphaHierarchy 1 (sparseWidth n)≤alphaHierarchy 1 n at h
  unfold doubleRank;omega

#print axioms sparseWidth_double
#print axioms doubleRank_drop
end DequeTraversal.DiagonalPrune.MWYZ
