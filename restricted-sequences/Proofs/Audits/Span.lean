import Init
import Init.Data.List.Perm

/-! Integer span averaging for partial chronological triangles. All three
edge lists may omit edges and may contain repeated numerical spans. -/
namespace DequeSpan

/-- The number of bits needed for a nonnegative integer; zero has no bits. -/
def bits : Nat → Nat
  | 0 => 0
  | n + 1 => (n+1).log2 + 1

private theorem bits_pos {a : Nat} (ha : 0<a) : bits a = a.log2+1 := by
  cases a with
  | zero => omega
  | succ a => rfl

theorem bits_monotone {a b : Nat} (h : a≤b) : bits a ≤ bits b := by
  by_cases ha : a=0
  · simp [ha, bits]
  · have hb : b≠0 := by omega
    rw [bits_pos (by omega : 0<a), bits_pos (by omega : 0<b)]
    exact Nat.succ_le_succ ((Nat.le_log2 hb).2 (Nat.le_trans (Nat.log2_self_le ha) h))

private theorem bits_double {a b : Nat} (hb : 0<b) (h : a+a≤b) : bits a < bits b := by
  by_cases ha : a=0
  · rw [ha,bits_pos hb]
    simp [bits]
  · have hx : bits (2*a) ≤ bits b := bits_monotone (by omega)
    rw [bits_pos (by omega : 0<2*a), Nat.log2_two_mul ha] at hx
    rw [bits_pos (by omega : 0<a)]
    omega

/-- For a positive whole, the shorter child's bit length loses at least
one and the other child's cannot increase. Slack in the split is allowed. -/
theorem split_gain (a b whole : Nat) (h : a+b≤whole) :
    bits a + bits b + (if 0<whole then 1 else 0) ≤ 2*bits whole := by
  by_cases hw : 0<whole
  · simp only [ite_eq_left hw]
    by_cases hab : a≤b
    · have := bits_double (a:=a) hw (by omega)
      have := bits_monotone (a:=b) (b:=whole) (by omega)
      omega
    · have := bits_double (a:=b) hw (by omega)
      have := bits_monotone (a:=a) (b:=whole) (by omega)
      omega
  · have hw' : whole=0 := by omega
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    simp [hw',ha,hb,bits]

structure Split where
  left : Nat
  right : Nat
  whole : Nat
  fits : left+right≤whole

private def weight (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

private theorem weight_perm {xs ys : List α} (hp : xs.Perm ys) (f : α → Nat) :
    weight xs f = weight ys f := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simpa [weight] using ih
  | swap => simp [weight,Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem weight_append (xs ys : List α) (f : α → Nat) :
    weight (xs++ys) f = weight xs f + weight ys f := by simp [weight,List.sum_append]

private theorem bounded (xs : List Nat) (B : Nat) (h : ∀ v ∈ xs, v≤B) :
    weight xs bits ≤ xs.length * bits B := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    have hx := bits_monotone (h x List.mem_cons_self)
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp [weight, Nat.succ_mul] at *
    omega

private theorem gains (ts : List Split) :
    weight (ts.map Split.left) bits + weight (ts.map Split.right) bits +
      weight (ts.map Split.whole) (fun v => if 0<v then 1 else 0)
        ≤ 2 * weight (ts.map Split.whole) bits := by
  induction ts with
  | nil => simp [weight]
  | cons t ts ih =>
    have hs := split_gain t.left t.right t.whole t.fits
    simp [weight] at *
    omega

/-- All three partial lists cover the full span multiset after restoring
their respective missing entries. Each missing short edge pays its bit
length. A missing long edge costs only its positive-span indicator. -/
theorem missing_budget {all : List Nat} (ts : List Split) (lp rp wp : List Nat)
    (left : ((ts.map Split.left)++lp).Perm all)
    (right : ((ts.map Split.right)++rp).Perm all)
    (whole : ((ts.map Split.whole)++wp).Perm all) :
    (all.filter (fun v => decide (0<v))).length ≤
      (lp.map bits).sum + (rp.map bits).sum + wp.length := by
  let pos := fun v : Nat => if 0<v then 1 else 0
  have hl := weight_perm left bits
  have hr := weight_perm right bits
  have hw := weight_perm whole bits
  have hp := weight_perm whole pos
  rw [weight_append] at hl hr hw hp
  have hg := gains ts
  have count (xs : List Nat) : weight xs pos = (xs.filter (fun v => decide (0<v))).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : 0<x <;> simp [pos,weight,hx] at * <;> omega
  have miss : weight wp pos ≤ wp.length := (count wp) ▸ List.length_filter_le _ _
  change (all.filter _).length ≤ weight lp bits + weight rp bits + wp.length
  rw [← count]
  change weight (ts.map Split.left) bits + weight (ts.map Split.right) bits +
    weight (ts.map Split.whole) pos ≤ 2 * weight (ts.map Split.whole) bits at hg
  omega

/-- For spans at most B, and at most d omitted entries per list, the
positive-span population is at most d(2 bits(B)+1). -/
theorem capped_budget {all : List Nat} (ts : List Split) (lp rp wp : List Nat)
    (left : ((ts.map Split.left)++lp).Perm all)
    (right : ((ts.map Split.right)++rp).Perm all)
    (whole : ((ts.map Split.whole)++wp).Perm all) (B d : Nat)
    (cap : ∀ v ∈ all, v≤B) (dl : lp.length≤d) (dr : rp.length≤d)
    (dw : wp.length≤d) :
    (all.filter (fun v => decide (0<v))).length ≤ d*(2*bits B+1) := by
  have getCap {xs extra : List Nat} (perm : (xs++extra).Perm all) :
      ∀ v ∈ extra, v≤B :=
    fun v hv => cap v (perm.mem_iff.1 (List.mem_append_right _ hv))
  have hl := Nat.le_trans (bounded lp B (getCap left)) (Nat.mul_le_mul_right (bits B) dl)
  have hr := Nat.le_trans (bounded rp B (getCap right)) (Nat.mul_le_mul_right (bits B) dr)
  have h := missing_budget ts lp rp wp left right whole
  change weight lp bits ≤ _ at hl
  change weight rp bits ≤ _ at hr
  change _ ≤ weight lp bits + weight rp bits + _ at h
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  omega

end DequeSpan
