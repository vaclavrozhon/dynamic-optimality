import Splay.CleanCapture

/-! Alternating matching on any contiguous part of a genuine near-spine
row. The first root is omitted, which is precisely phase false on the
full path (including the deletion source). -/
namespace DequeSplay.Cohort
open Forest

def advance (b : Bool) : List α→Bool
  | [] => b
  | _::xs => advance (!b) xs

def keep (b : Bool) : List α→List α
  | [] => []
  | x::xs => if b then x::keep (!b) xs else keep (!b) xs

def matchRow : Bool→List α→List (α×α)
  | _, [] => []
  | false, _::xs => matchRow true xs
  | true, [_] => []
  | true, x::y::xs => (x,y)::matchRow true xs

def trimHead (b : Bool) (xs : List α) := if b then [] else xs.take 1

theorem keep_append (b : Bool) (xs ys : List α) :
    keep b (xs++ys) = keep b xs++keep (advance b xs) ys := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => cases b <;> simp [keep,advance,ih]

theorem keep_sublist (b : Bool) (xs : List α) : (keep b xs).Sublist xs := by
  induction xs generalizing b with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    cases b
    · exact (ih _).cons x
    · exact (ih _).cons_cons x

theorem keep_length (b : Bool) (xs : List α) :
    (keep b xs).length=(xs.length+(if b then 1 else 0))/2 := by
  induction xs generalizing b with
  | nil => cases b <;> simp [keep]
  | cons x xs ih => cases b <;> simp [keep,ih] <;> omega

theorem keep_bounds (b : Bool) (xs : List α) :
    xs.length/2 ≤ (keep b xs).length ∧ (keep b xs).length≤(xs.length+1)/2 := by
  rw [keep_length]; cases b <;> simp <;> omega

def consecutive : List α→List (α×α)
  | [] | [_] => []
  | a::b::xs => (a,b)::consecutive (b::xs)

theorem match_adj (b : Bool) (xs : List Nat) :
    (matchRow b xs).Sublist (consecutive xs) := by
  induction b,xs using matchRow.induct with
  | case1 b => simp [matchRow,consecutive]
  | case2 x xs ih =>
    cases xs with
    | nil => simp [matchRow,consecutive]
    | cons y ys => exact ih.cons _
  | case3 => simp [matchRow,consecutive]
  | case4 x y xs ih =>
    cases xs with
    | nil => simp [matchRow,consecutive]
    | cons z zs => exact (ih.cons _).cons_cons _

theorem match_front (b : Bool) (xs ys : List α) :
    (matchRow b xs).Sublist (matchRow b (xs++ys)) := by
  induction b,xs using matchRow.induct with
  | case1 => simp [matchRow]
  | case2 _ _ ih => exact ih
  | case3 => simp [matchRow]
  | case4 x y zs ih => exact ih.cons_cons (x,y)

theorem match_after (b : Bool) (xs ys : List α) :
    (matchRow (advance b xs) ys).Sublist (matchRow b (xs++ys)) := by
  induction xs generalizing b with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    cases b
    · exact ih true
    · have step : (matchRow false (xs++ys)).Sublist (matchRow true (x::(xs++ys))) := by
        cases xs++ys with
        | nil => simp [matchRow]
        | cons z zs => exact (List.Sublist.refl _).cons _
      exact (ih false).trans step

theorem match_infix (b : Bool) (xs ys zs : List α) :
    (matchRow (advance b xs) ys).Sublist (matchRow b (xs++ys++zs)) := by
  rw [List.append_assoc]
  exact (match_front _ ys zs).trans (match_after b xs (ys++zs))

/-- Every member lost in a pairing round is the initial nonwinning
position or the second coordinate of a pair internal to the run. -/
theorem alive_or_first_or_loss (b : Bool) (xs : List α) {y : α} (h : y∈xs) :
    y∈keep b xs ∨ y∈trimHead b xs ∨ ∃x,(x,y)∈matchRow b xs := by
  induction b,xs using matchRow.induct with
  | case1 => simp at h
  | case2 x xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact Or.inr (Or.inl (by simp [trimHead]))
    · rcases ih m with alive|head|lost
      · exact .inl alive
      · simp [trimHead] at head
      · exact .inr (.inr lost)
  | case3 x => exact .inl (by simpa [keep] using h)
  | case4 x z xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact .inl List.mem_cons_self
    · rcases List.mem_cons.mp m with rfl|tail
      · exact .inr (.inr ⟨x,List.mem_cons_self⟩)
      · rcases ih tail with alive|head|⟨a,loss⟩
        · exact .inl (List.mem_cons_of_mem _ alive)
        · simp [trimHead] at head
        · exact .inr (.inr ⟨a,List.mem_cons_of_mem _ loss⟩)

theorem match_real (s : Forest) : matchRow true s.roots=s.links := by
  induction s using pairOff.induct <;> simp_all [matchRow,roots,links]

theorem keep_real (s : Forest) : keep true s.roots=s.pairOff.roots := by
  induction s using pairOff.induct <;> simp_all [keep,roots,pairOff,one]

end DequeSplay.Cohort
