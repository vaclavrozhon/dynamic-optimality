import Mathlib.Tactic

/-! Counting on persistent owner columns and the actual, successively thinned lists
of a Splay release. Every adjacent pair below has its original spatial order. -/
namespace DequeSplay.CohortBudget

def bill {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

@[simp] theorem bill_nil {α : Type} (f : α → Nat) : bill [] f = 0 := rfl
@[simp] theorem bill_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    bill (x::xs) f = f x + bill xs f := rfl

theorem bill_mono {α : Type} {xs : List α} {f g : α → Nat}
    (bound : ∀ x ∈ xs, f x ≤ g x) : bill xs f ≤ bill xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (bound x (by simp)) (ih (fun a ha => bound a (by simp [ha])))

theorem bill_add {α : Type} (xs : List α) (f g : α → Nat) :
    bill xs (fun x => f x + g x) = bill xs f + bill xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [bill_cons,ih]; omega

theorem bill_mul {α : Type} (k : Nat) (xs : List α) (f : α → Nat) :
    bill xs (fun x => k * f x) = k * bill xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [bill_cons,ih,Nat.mul_add]

theorem bill_sublist {α : Type} {xs ys : List α} (sub : xs.Sublist ys) (f : α → Nat) :
    bill xs f ≤ bill ys f := by
  induction sub with
  | slnil => simp
  | cons a h ih => simp only [bill_cons]; omega
  | cons_cons a h ih => simp only [bill_cons]; omega

def adj : List Nat → List (Nat × Nat)
  | [] | [_] => []
  | a::b::xs => (a,b)::adj (b::xs)

def nongrowth (h : Nat → Nat) (e : Nat × Nat) : Nat := if h e.2 ≤ h e.1 then 1 else 0
def rise (h : Nat → Nat) (e : Nat × Nat) : Nat := h e.2 - h e.1
def drop (h : Nat → Nat) (e : Nat × Nat) : Nat := h e.1 - h e.2
def capped (h : Nat → Nat) (p x : Nat) : Nat := min (h p) (h x)

/-- The entire increase along a height-capped row is paid by its final
potential and its decreases. The extra head term makes the induction exact. -/
theorem rises_with_head (f : Nat → Nat) (H : Nat) (a : Nat) (xs : List Nat)
    (bound : ∀ x ∈ a::xs, f x ≤ H) :
    bill (adj (a::xs)) (rise f) + f a ≤ H + bill (adj (a::xs)) (drop f) := by
  induction xs generalizing a with
  | nil => simpa [adj] using bound a (by simp)
  | cons b bs ih =>
    have i := ih b (fun x hx => bound x (by simp at hx ⊢; tauto))
    simp only [adj,bill_cons,rise,drop] at i ⊢
    omega

theorem row_rises (h : Nat → Nat) (p : Nat) (xs : List Nat) :
    bill (adj xs) (rise (capped h p)) ≤ h p + bill (adj xs) (drop (capped h p)) := by
  cases xs with
  | nil => simp [adj]
  | cons a xs =>
    have i := rises_with_head (capped h p) (h p) a xs (fun _ _ => Nat.min_le_left _ _)
    omega

/-- When y next loses to x under its former fellow child of p, the decrease
in y's owner column is precisely the capped increase across x,y on the active row. -/
theorem switch_drop (h : Nat → Nat) (p x y : Nat) :
    capped h y p - capped h y x = rise (capped h p) (x,y) := by
  simp only [capped,rise]; omega

/-- Consecutive physical pairings are a sublist of the active row's adjacent
pairs (a different clipped parity and omitted boundary pairs are allowed). -/
theorem all_age_row (h : Nat → Nat) (p : Nat) {pairs : List (Nat × Nat)} {xs : List Nat}
    (inside : pairs.Sublist (adj xs)) :
    bill pairs (fun e => capped h e.2 p - capped h e.2 e.1) ≤
      h p + bill (adj xs) (drop (capped h p)) := by
  have eq : (fun e : Nat × Nat => capped h e.2 p - capped h e.2 e.1) = rise (capped h p) := by
    funext e; exact switch_drop h p e.1 e.2
  rw [eq]
  exact (bill_sublist inside _).trans (row_rises h p xs)

theorem every_transition (f : Nat → Nat) (xs : List Nat) :
    (adj xs).length ≤ bill (adj xs) (rise f) + bill (adj xs) (nongrowth f) := by
  have per (l : List (Nat × Nat)) : l.length ≤ bill l (rise f) + bill l (nongrowth f) := by
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.length_cons,bill_cons,rise,nongrowth]
      split <;> omega
  exact per _

theorem column (h : Nat → Nat) (y : Nat) (owners : List Nat) :
    owners.length ≤ 1 + h y + bill (adj owners) (nongrowth (capped h y)) +
      bill (adj owners) (drop (capped h y)) := by
  have len : owners.length ≤ 1+(adj owners).length := by
    induction owners using adj.induct with
    | case1 => decide
    | case2 => simp [adj]
    | case3 a b tail ih => simp only [adj,List.length_cons] at *; omega
  have one := every_transition (capped h y) owners
  have rows := row_rises h y owners
  omega

theorem ordinary_grows {h : Nat → Nat} {p x y : Nat}
    (prev : h p < h x) (now : h x < h y) : capped h y p < capped h y x := by
  simp only [capped]; omega

/-- A positive indicator is charged once when either of the two physical
captures fails to rise. No condition on external siblings or on y's later fate. -/
theorem ordinary_nongrowth (h : Nat → Nat) (p x y : Nat) :
    nongrowth (capped h y) (p,x) ≤ nongrowth h (p,x) + nongrowth h (x,y) := by
  change (if capped h y x ≤ capped h y p then 1 else 0) ≤
    (if h x ≤ h p then 1 else 0) + (if h y ≤ h x then 1 else 0)
  by_cases e : capped h y x ≤ capped h y p
  · rw [if_pos e]
    by_cases hx : h x ≤ h p
    · rw [if_pos hx]; omega
    · have hy : h y ≤ h x := by
        by_contra! z
        exact (Nat.not_lt_of_ge e) (ordinary_grows (Nat.lt_of_not_ge hx) z)
      rw [if_pos hy]; omega
  · rw [if_neg e]; exact Nat.zero_le _

def columnMass (columns : List (Nat × List Nat)) : Nat := bill columns (fun c => c.2.length)
def columnFailures (h : Nat → Nat) (columns : List (Nat × List Nat)) : Nat :=
  bill columns (fun c => bill (adj c.2) (nongrowth (capped h c.1)))
def columnDrops (h : Nat → Nat) (columns : List (Nat × List Nat)) : Nat :=
  bill columns (fun c => bill (adj c.2) (drop (capped h c.1)))

theorem column_mass_bound (h : Nat → Nat) (columns : List (Nat × List Nat)) :
    columnMass columns ≤ bill columns (fun c => 1+h c.1) + columnFailures h columns +
      columnDrops h columns := by
  induction columns with
  | nil => simp [columnMass,columnFailures,columnDrops]
  | cons c cs ih =>
    have one := column h c.1 c.2
    simp only [columnMass,columnFailures,columnDrops,bill_cons] at ih ⊢
    omega

end DequeSplay.CohortBudget
