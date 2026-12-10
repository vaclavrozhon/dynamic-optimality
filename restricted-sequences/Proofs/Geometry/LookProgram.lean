import Heights.Cartesian

/-! Six genuine operations on the current deque. A look pays the identical
strict record scan as a pop, retaining its source and stamping every record. -/
namespace DequeLooks
open DequeHeights

inductive Action where
  | pushL | pushR | popL | popR | lookL | lookR
  deriving DecidableEq, Repr

abbrev Program := List (Int × Action)

def step (t : Int) (a : Action) (xs : List Int) : List Int :=
  match a with
  | .pushL => t::xs
  | .pushR => xs++[t]
  | .popL => (scan t xs).tail
  | .popR => ((scan t xs.reverse).tail).reverse
  | .lookL => scan t xs
  | .lookR => (scan t xs.reverse).reverse

def price (t : Int) (a : Action) (xs : List Int) : Nat :=
  match a with
  | .pushL | .pushR => 1
  | .popL | .lookL => (scan t xs).count t
  | .popR | .lookR => (scan t xs.reverse).count t

def Cost (xs : List Int) : Program → Nat
  | [] => 0
  | (t,a)::p => price t a xs+Cost (step t a xs) p

def Run (xs : List Int) : Program → List Int
  | [] => xs
  | (t,a)::p => Run (step t a xs) p

def Legal (a : Action) (xs : List Int) : Prop :=
  match a with
  | .pushL | .pushR => True
  | _ => xs≠[]

def Valid (xs : List Int) : Program → Prop
  | [] => True
  | (t,a)::p => (∀x∈xs,x<t) ∧ Legal a xs ∧ Valid (step t a xs) p

def LocalBound (D : Nat) : Prop := ∀xs : List Int, ∀p : Program, Valid xs p →
    8≤xs.length → p.length≤xs.length/4 → Cost xs p≤D*xs.length

end DequeLooks
