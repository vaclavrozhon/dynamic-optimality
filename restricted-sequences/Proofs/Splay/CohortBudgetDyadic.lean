import Splay.CohortBudgetLedger

/-! Target populations occur in one exact activity bin. A donor used in the
lower bins pays a geometric series dominated by its own true activity. -/
namespace DequeSplay.CohortBudget

def rank (F : Nat → Nat) (x : Nat) := (1+F x).log2
def targets (F : Nat → Nat) (n j : Nat) := (List.range n).filter (fun x => rank F x == j)
def donors (F : Nat → Nat) (n j : Nat) := (List.range n).filter (fun x => decide (j ≤ rank F x))

theorem bill_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    bill xs (fun x => bill ys (f x)) = bill ys (fun y => bill xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [bill]
  | cons a xs ih =>
    simp only [bill_cons,ih]
    exact (bill_add ys (f a) (fun y => bill xs (fun x => f x y))).symm

theorem bill_filter {α : Type} (xs : List α) (f : α → Nat) (pred : α → Bool) :
    bill (xs.filter pred) f = bill xs (fun x => if pred x then f x else 0) := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases ha : pred a <;> simp [ha, ih]

theorem filter_len {α : Type} (xs : List α) (pred : α → Bool) :
    (xs.filter pred).length = bill xs (fun x => if pred x then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases ha : pred a <;> simp [ha,ih,Nat.add_comm]

theorem one_bin (t a c : Nat) :
    bill (List.range t) (fun j => if a=j then c else 0) = if a<t then c else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ,bill_append,ih]
    simp only [bill_cons,bill_nil,Nat.add_zero]
    rcases Nat.lt_trichotomy a t with lt | eq | gt
    · simp [lt,Nat.ne_of_lt lt,show a≤t by omega]
    · subst a; simp
    · simp [Nat.ne_of_gt gt,show ¬a<t by omega,show ¬a≤t by omega]

theorem target_bank (F : Nat → Nat) (n cap : Nat) :
    bill (List.range cap) (fun j => bill (targets F n j) F) ≤ bill (List.range n) F := by
  unfold targets
  simp only [bill_filter,beq_iff_eq]
  rw [bill_swap]
  apply bill_mono
  intro x _
  rw [one_bin]
  split <;> omega

theorem dyadic_sum (cap h : Nat) :
    bill (List.range cap) (fun j => if j≤h then 2^j else 0) ≤ 2*2^h := by
  have exactSum (t : Nat) : bill (List.range t) (fun j => 2^j) + 1 = 2^t := by
    induction t with
    | zero => decide
    | succ t ih => rw [List.range_succ,bill_append,pow_succ]; simp only [bill_cons,bill_nil,Nat.add_zero]; omega
  have trunc : bill (List.range cap) (fun j => if j≤h then 2^j else 0) =
      bill (List.range (min cap (h+1))) (fun j => 2^j) := by
    induction cap with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,bill_append,ih]
      by_cases c : n≤h
      · rw [Nat.min_eq_left (by omega : n≤h+1),Nat.min_eq_left (by omega : n+1≤h+1),List.range_succ]
        simp [c]
      · rw [Nat.min_eq_right (by omega : h+1≤n),Nat.min_eq_right (by omega : h+1≤n+1)]
        simp [c]
  have e := exactSum (min cap (h+1))
  have up : 2^min cap (h+1) ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  rw [pow_succ] at up
  omega

theorem donor_bank (F : Nat → Nat) (n cap : Nat) :
    bill (List.range cap) (fun j => 2^j*(donors F n j).length) ≤
      2*bill (List.range n) (fun x => 1+F x) := by
  unfold donors
  simp only [filter_len,decide_eq_true_eq]
  have point (j : Nat) : 2^j*bill (List.range n) (fun x => if j≤rank F x then 1 else 0) =
      bill (List.range n) (fun x => if j≤rank F x then 2^j else 0) := by
    rw [←bill_mul]
    unfold bill
    congr 1
    apply List.map_congr_left
    intro x _
    split <;> simp
  simp_rw [point]
  rw [bill_swap, ←bill_mul]
  apply bill_mono
  intro x _
  exact (dyadic_sum cap (rank F x)).trans (Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega : 1+F x ≠ 0)))

theorem sum_layers {α : Type} (xs : List α) (level : α → Nat) (cap : Nat)
    (bound : ∀ x ∈ xs, level x < cap) :
    bill (List.range cap) (fun j => (xs.filter (fun x => level x == j)).length) = xs.length := by
  induction xs with
  | nil => simp [bill]
  | cons a as ih =>
    have old := ih (fun x hx => bound x (by simp [hx]))
    have small := bound a (by simp)
    have point (j : Nat) : ((a::as).filter (fun x=>level x == j)).length =
        (if level a=j then 1 else 0) + (as.filter (fun x=>level x == j)).length := by
      by_cases h : level a=j <;> simp [h,Nat.add_comm]
    simp_rw [point]
    rw [bill_add,one_bin,if_pos small,old]
    simp [Nat.add_comm]

/-- The input rectangle is required only on nonempty donor lists. Its
coefficient is independent of the number of activity bins. -/
theorem aggregate_layers {α : Type} (F : Nat → Nat) (vertices cap C : Nat)
    (xs : List α) (level : α → Nat)
    (bound : ∀ x ∈ xs, level x < cap)
    (rect : ∀ j<cap, (xs.filter (fun x=>level x==j)).length ≤
      bill (targets F vertices j) F + C*2^j*(donors F vertices j).length) :
    xs.length ≤ (1+2*C)*bill (List.range vertices) (fun x => 1+F x) := by
  rw [←sum_layers xs level cap bound]
  have p := bill_mono (xs:=List.range cap) (fun j hj => rect j (List.mem_range.mp hj))
  have sq : (fun j => C*2^j*(donors F vertices j).length) =
      (fun j => C*(2^j*(donors F vertices j).length)) := by funext j; ring
  rw [bill_add,sq,bill_mul] at p
  have a := target_bank F vertices cap
  have b := Nat.mul_le_mul_left C (donor_bank F vertices cap)
  have c : bill (List.range vertices) F ≤ bill (List.range vertices) (fun x => 1+F x) :=
    bill_mono (fun _ _=>by omega)
  nlinarith only [p,a,b,c]

end DequeSplay.CohortBudget
