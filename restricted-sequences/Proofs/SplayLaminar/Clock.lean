module
public import Challenge.MainDefinitions
import all Solution.Ackermann
import Mathlib.Data.Nat.Log

/-! Inverse thresholds of the clipped logarithm hierarchy used by the
spatial refinement of Splay preorder visits. No Splay or interval estimate
is assumed by the arithmetic in this module. -/
@[expose] public section
namespace SplayLaminar
open SplayTree Solution.Ackermann
noncomputable section

abbrev cutoff : Nat := 64

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => f (iterate f t x)

theorem iterate_step (f : Nat → Nat) (t x : Nat) :
    iterate f (t+1) x = iterate f t (f x) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [iterate] using congrArg f ih

def threshold : Nat → Nat → Nat
  | 0, t => 2^t
  | j+1, t => iterate (threshold j) t cutoff

private theorem iterate_growth (f : Nat → Nat) (h : ∀t, 2^t ≤ f t) (t : Nat) :
    cutoff * 2^t ≤ iterate f t cutoff := by
  induction t with
  | zero => simp [iterate]
  | succ t ih =>
    have pos : 1 ≤ iterate f t cutoff := by
      have u := Nat.one_le_two_pow (n := t)
      change 64*2^t ≤ _ at ih
      omega
    have d := (two_mul_le_two_pow _ pos).trans (h _)
    change cutoff * 2^(t+1) ≤ f (iterate f t cutoff)
    rw [pow_succ]
    nlinarith

theorem threshold_pow : ∀j t, 2^t ≤ threshold j t := by
  intro j
  induction j with
  | zero => intro t; rfl
  | succ j ih =>
    intro t
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<cutoff)).trans (iterate_growth _ ih t)

theorem threshold_inflates (j x : Nat) : x < threshold j x :=
  (Nat.lt_two_pow_self).trans_le (threshold_pow j x)

theorem threshold_mono (j : Nat) : Monotone (threshold j) := by
  cases j with
  | zero => intro a b ab; exact Nat.pow_le_pow_right (by decide) ab
  | succ j =>
    apply monotone_nat_of_le_succ
    intro t
    exact (threshold_inflates j (iterate (threshold j) t cutoff)).le

theorem exists_threshold (j x : Nat) : ∃t, cutoff ≤ t ∧ x ≤ threshold j t :=
  ⟨max cutoff x, le_max_left _ _, (le_max_right _ _).trans (threshold_inflates _ _).le⟩

def row (j x : Nat) : Nat := Nat.find (exists_threshold j x)

theorem row_floor (j x : Nat) : cutoff ≤ row j x := (Nat.find_spec (exists_threshold j x)).1

theorem row_galois {j x t : Nat} (floor : cutoff ≤ t) :
    row j x ≤ t ↔ x ≤ threshold j t := by
  constructor
  · intro h
    exact (Nat.find_spec (exists_threshold j x)).2.trans (threshold_mono _ h)
  · intro h
    exact Nat.find_min' (exists_threshold j x) ⟨floor,h⟩

theorem row_mono (j : Nat) : Monotone (row j) := by
  intro a b ab
  exact (row_galois (row_floor j b)).2 (ab.trans (Nat.find_spec (exists_threshold j b)).2)

theorem row_zero (x : Nat) : row 0 x = max cutoff (Nat.clog 2 x) := by
  apply Nat.le_antisymm
  · apply (row_galois (le_max_left _ _)).2
    exact (Nat.le_pow_clog (by decide : 1<2) x).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  · exact max_le (row_floor _ _) ((Nat.clog_le_iff_le_pow (by decide : 1<2)).2
      (Nat.find_spec (exists_threshold 0 x)).2)

theorem row_le_zero (j x : Nat) : row j x ≤ row 0 x :=
  (row_galois (row_floor 0 x)).2
    ((Nat.find_spec (exists_threshold 0 x)).2.trans (threshold_pow j _))

theorem row_at_floor (j x : Nat) (h : x≤cutoff) : row j x = cutoff :=
  Nat.le_antisymm ((row_galois (le_refl cutoff)).2 (h.trans (threshold_inflates _ _).le)) (row_floor _ _)

theorem iter_threshold_floor (j t : Nat) : cutoff ≤ iterate (threshold j) t cutoff := by
  have h := iterate_growth _ (threshold_pow j) t
  have o := Nat.one_le_two_pow (n := t)
  change 64*2^t≤_ at h
  change 64≤_
  omega

theorem iter_galois (j t x : Nat) :
    iterate (row j) t x ≤ cutoff ↔ x ≤ iterate (threshold j) t cutoff := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [iterate_step, ih]
    exact row_galois (iter_threshold_floor j t)

theorem some_clock (j x : Nat) : ∃t, iterate (row j) t x ≤ cutoff :=
  ⟨row (j+1) x,(iter_galois j _ x).2 (Nat.find_spec (exists_threshold (j+1) x)).2⟩

def clock (j x : Nat) : Nat := Nat.find (some_clock j x)

theorem clock_galois {j t x : Nat} : clock j x ≤ t ↔ iterate (row j) t x ≤ cutoff := by
  constructor
  · intro h
    have first := (iter_galois j _ x).1 (Nat.find_spec (some_clock j x))
    exact (iter_galois j _ x).2 (first.trans (threshold_mono (j+1) h))
  · exact Nat.find_min' (some_clock j x)

theorem row_succ (j x : Nat) : row (j+1) x = max cutoff (clock j x) := by
  apply Nat.le_antisymm
  · apply (row_galois (le_max_left _ _)).2
    exact (iter_galois j _ _).1 (clock_galois.1 (le_max_right _ _))
  · apply max_le (row_floor _ _)
    exact clock_galois.2 ((iter_galois j _ _).2 (Nat.find_spec (exists_threshold (j+1) x)).2)

theorem clock_step (j x : Nat) (active : cutoff < x) :
    clock j x = clock j (row j x) + 1 := by
  have nz : clock j x ≠ 0 := by
    intro eq
    have h := (clock_galois (j:=j) (x:=x) (t:=0)).1 (Nat.le_zero.mpr eq)
    change x≤cutoff at h
    omega
  apply Nat.le_antisymm
  · apply clock_galois.2
    rw [iterate_step]
    exact (clock_galois.1 (Nat.le_refl (clock j (row j x))))
  · cases eq : clock j x with
    | zero => contradiction
    | succ t =>
      have h := (clock_galois (j:=j) (x:=x) (t:=t+1)).1 eq.le
      rw [iterate_step] at h
      exact Nat.succ_le_succ (clock_galois.2 h)


private theorem odd_le_pow (u : Nat) (hu : 3≤u) : 2*u+1 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ]
    omega

theorem row_half (j x : Nat) : row j x ≤ max cutoff (x/2) := by
  apply (row_galois (le_max_left _ _)).2
  apply Nat.le_trans _ (threshold_pow j _)
  by_cases h : 3 ≤ x/2
  · apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have ineq := odd_le_pow (x/2) h
    omega
  · apply Nat.le_trans (show x≤64 by omega)
    exact Nat.le_trans (by decide : 64≤2^cutoff)
      (Nat.pow_le_pow_right (by decide) (le_max_left _ _))

theorem row_drops (j x : Nat) (h : cutoff<x) : row j x < x := by
  have half := row_half j x
  exact lt_of_le_of_lt half (max_lt h (Nat.div_lt_self (by omega) (by decide)))

theorem row_small (j x : Nat) (h : x ≤ 2*cutoff+1) : row j x = cutoff := by
  have q : x/2 ≤ cutoff := by omega
  exact Nat.le_antisymm ((row_half j x).trans (max_le (le_refl _) q)) (row_floor j x)

theorem row_halves (j x : Nat) (h : 2*cutoff≤x) : row j x ≤ x/2 :=
  (row_half j x).trans (max_le (by omega) (le_refl _))

theorem clock_pow (j t x : Nat) (h : x≤2^t*cutoff) : clock j x ≤ t := by
  apply clock_galois.2
  induction t generalizing x with
  | zero => simpa [iterate] using h
  | succ t ih =>
    rw [iterate_step]
    apply ih
    apply (row_half j x).trans
    apply max_le
    · exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    · rw [pow_succ] at h
      have eq : 2^t*2*cutoff = (2^t*cutoff)*2 := by ring
      rw [eq] at h
      omega

theorem clock_le_clog (j x : Nat) : clock j x ≤ Nat.clog 2 x :=
  clock_pow _ _ _ ((Nat.le_pow_clog (by decide : 1<2) x).trans
    (Nat.le_mul_of_pos_right _ (by decide : 0<cutoff)))

theorem row_succ_clog (j x : Nat) (active : cutoff < row (j+1) x) :
    row (j+1) x ≤ Nat.clog 2 (row j x)+1 := by
  rw [row_succ] at active ⊢
  have a : cutoff < clock j x := (lt_max_iff.1 active).resolve_left (by omega)
  rw [max_eq_right a.le]
  have live : cutoff<x := by
    by_contra! small
    have z := (clock_galois (j:=j) (x:=x) (t:=0)).2 small
    omega
  rw [clock_step j x live]
  exact Nat.succ_le_succ (clock_le_clog _ _)

theorem row_height_lt (j x : Nat) (active : cutoff < row j x) :
    row (j+1) x < row j x := by
  by_cases h : cutoff < row (j+1) x
  · have upper := row_succ_clog j x h
    have ny := odd_le_pow (row j x/2) (by change 64<_ at active; omega)
    have p : row j x≤2^(row j x/2) := by omega
    have q := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 p
    change 64 < _ at active
    omega
  · omega

theorem row_fixed_unbounded (j t : Nat) : ∃x, t < row j x := by
  let u := max cutoff t
  refine ⟨threshold j u+1,?_⟩
  have h : u < row j (threshold j u+1) := by
    have v := row_galois (j:=j) (x:=threshold j u+1) (t:=u) (le_max_left _ _)
    omega
  exact (le_max_right _ _).trans_lt h

private theorem ack_iter (j : Nat) : ∀t, 1≤t →
    ackermann (j+2) t = iterate (ackermann (j+1)) t 2
  | 1, _ => rfl
  | t+2, _ => by
    change ackermann (j+1) (ackermann (j+2) (t+1)) =
      ackermann (j+1) (iterate (ackermann (j+1)) (t+1) 2)
    rw [ack_iter j (t+1) (by omega)]

theorem threshold_ack : ∀j t, cutoff ≤ t → ackermann (j+1) t ≤ threshold j t := by
  intro j
  induction j with
  | zero => intro t _; rfl
  | succ j ih =>
    have cmp : ∀n, iterate (ackermann (j+1)) n 2 ≤ iterate (threshold j) n cutoff := by
      intro n
      induction n with
      | zero => exact (by decide : 2≤cutoff)
      | succ n hn =>
        exact ((ack_strictMono_j _).monotone hn).trans (ih _ (iter_threshold_floor j n))
    intro t ht
    rw [ack_iter j t (by change 64≤t at ht;omega)]
    exact cmp t

theorem diagonal_witness (x : Nat) : row (alpha0 x-1) x = cutoff := by
  obtain ⟨one,cover,_⟩ := invAck_spec x
  change 1≤alpha0 x at one
  have eq : alpha0 x - 1 + 1 = alpha0 x := by omega
  have h := threshold_ack (alpha0 x-1) cutoff (le_refl _)
  rw [eq] at h
  apply Nat.le_antisymm _ (row_floor _ _)
  exact (row_galois (le_refl cutoff)).2 (cover.trans (((ack_strictMono_j _).monotone
    (by decide : 1≤cutoff)).trans h))

def rank (x : Nat) : Nat := Nat.find (show ∃j, row j x = cutoff from ⟨_,diagonal_witness x⟩)

theorem rank_spec (x : Nat) : row (rank x) x = cutoff := by
  exact Nat.find_spec (show ∃j, row j x = cutoff from ⟨_,diagonal_witness x⟩)
theorem rank_le_alpha0 (x : Nat) : rank x ≤ alpha0 x-1 := Nat.find_min' _ (diagonal_witness x)

#print axioms threshold_ack
#print axioms row_succ
#print axioms rank_le_alpha0
end
end SplayLaminar
