import Mathlib

/-! A two-pass bound for the local density of exceptions to a pairing.
A slot is either unmatched or carries one true pair. If a pair is not
flagged from either direction, every interval containing that pair has
at most d times its pair count plus d unmatched slots. -/
namespace SplayHoleDensity
variable {α : Type}

def pairs (xs : List (Option α)) : List α := xs.filterMap id
def holes : List (Option α) → Nat
  | [] => 0
  | none::xs => 1+holes xs
  | some _::xs => holes xs

def balance (d a : Nat) : List (Option α) → Nat
  | [] => a
  | none::xs => balance d (a+1) xs
  | some _::xs => balance d (a-d) xs

def flags (d a : Nat) : List (Option α) → List α
  | [] => []
  | none::xs => flags d (a+1) xs
  | some p::xs => if d ≤ a then p::flags d (a-d) xs else flags d (a-d) xs

@[simp] theorem holes_append (a b : List (Option α)) : holes (a++b)=holes a+holes b := by
  induction a with
  | nil=>simp [holes]
  | cons x xs ih=>cases x <;> simp [holes,ih,Nat.add_assoc]

@[simp] theorem pairs_append (a b : List (Option α)) : pairs (a++b)=pairs a++pairs b := by
  simp [pairs]

theorem holes_reverse (xs : List (Option α)) : holes xs.reverse=holes xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases x <;> simp [List.reverse_cons,holes,ih,Nat.add_comm]

theorem pairs_reverse (xs : List (Option α)) : pairs xs.reverse=(pairs xs).reverse := by
  simp [pairs]

theorem balance_append (d s : Nat) (a b : List (Option α)) :
    balance d s (a++b)=balance d (balance d s a) b := by
  induction a generalizing s with
  | nil=>rfl
  | cons x xs ih=>cases x <;> simp [balance,ih]

theorem flags_append (d s : Nat) (a b : List (Option α)) :
    flags d s (a++b)=flags d s a ++ flags d (balance d s a) b := by
  induction a generalizing s with
  | nil=>rfl
  | cons x xs ih=>cases x <;> by_cases ds : d ≤ s <;> simp [flags,balance,ds,ih]

theorem flag_budget (d s : Nat) (xs : List (Option α)) :
    d*(flags d s xs).length+balance d s xs ≤ s+holes xs := by
  induction xs generalizing s with
  | nil=>simp [flags,balance,holes]
  | cons ax xs ih=>
    cases ax with
    | none=>simpa [flags,balance,holes,Nat.add_assoc] using ih (s+1)
    | some x=>
      have next:=ih (s-d)
      by_cases ds : d ≤ s <;> simp [flags,balance,holes,ds,Nat.mul_add] <;> omega

theorem cost_balance (d s : Nat) (xs : List (Option α)) :
    s+holes xs ≤ d*(pairs xs).length+balance d s xs := by
  induction xs generalizing s with
  | nil=>simp [pairs,balance,holes]
  | cons ax xs ih=>
    cases ax with
    | none=>simpa [pairs,balance,holes,Nat.add_assoc] using ih (s+1)
    | some x=>
      have next:=ih (s-d)
      simp [pairs,balance,holes,Nat.mul_add] at next ⊢
      omega

def bad (d : Nat) (xs : List (Option α)):=flags d 0 xs++flags d 0 xs.reverse

theorem bad_budget (d : Nat) (xs : List (Option α)) :
    d*(bad d xs).length ≤ 2*holes xs := by
  have a:=flag_budget d 0 xs
  have b:=flag_budget d 0 xs.reverse
  rw [holes_reverse] at b
  simp only [bad,List.length_append,Nat.mul_add]
  omega

private theorem half_window (d : Nat) (outer inner rest : List (Option α)) (e : α)
    (safe : e∉flags d 0 (outer++inner++some e::rest)) :
    holes inner  ≤  d*(pairs inner).length+d := by
  rw [flags_append] at safe
  have no : e∉flags d (balance d 0 (outer++inner)) (some e::rest) :=
    fun mem=>safe (List.mem_append_right _ mem)
  have high : balance d 0 (outer++inner)<d := by
    by_contra bad
    have large:=Nat.le_of_not_gt bad
    exact no (by simp [flags,large])
  have due:=cost_balance d (balance d 0 outer) inner
  rw [balance_append] at high
  omega

theorem window (d : Nat) (u l r v : List (Option α)) (e : α)
    (safe : e∉bad d (u++l++some e::(r++v))) :
    holes (l++some e::r) ≤ d*((pairs (l++some e::r)).length+1) := by
  have one:=half_window d u l (r++v) e (fun m=>safe (List.mem_append_left _ m))
  have rev : e∉flags d 0 (v.reverse++r.reverse++some e::(l.reverse++u.reverse)) := by
    intro mem
    apply safe
    apply List.mem_append_right
    simpa [List.reverse_cons,List.append_assoc] using mem
  have two:=half_window d v.reverse r.reverse (l.reverse++u.reverse) e rev
  rw [holes_reverse,pairs_reverse,List.length_reverse] at two
  simp [holes,pairs,List.length_append,Nat.mul_add] at one two ⊢
  omega

end SplayHoleDensity
