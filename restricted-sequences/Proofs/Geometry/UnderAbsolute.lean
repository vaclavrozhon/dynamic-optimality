import Geometry.UnderProgram
import Geometry.UnderEquivalence

/-! Static deletion scans with arbitrary integer clocks, initial heights,
and far thresholds. Every near fee includes its mandatory source. -/
namespace DequeUnderAbs
open DequeUnder DequeHeights

abbrev Program := List (Int × Command)

def step (s : Int) (c : Command) (xs : List Int) : List Int :=
  match c with
  | .idle => xs
  | .push => s::xs
  | .near k => scanFrom s (min k (xs.headD 0)) xs.tail
  | .far k => (scanFrom s k xs.reverse).reverse

def price (s : Int) (c : Command) (xs : List Int) : Nat :=
  match c with
  | .idle => 0
  | .push => 1
  | .near k => 1+(scanFrom s (min k (xs.headD 0)) xs.tail).count s
  | .far k => (scanFrom s k xs.reverse).count s

def Cost (xs : List Int) : Program → Nat
  | [] => 0
  | (s,c)::rest => price s c xs+Cost (step s c xs) rest

def Legal (xs : List Int) : Program → Prop
  | [] => True
  | (s,c)::rest => DequeEquiv.Fresh s xs ∧ (∀k,c=.near k→xs≠[]) ∧ c≠.push ∧ Legal (step s c xs) rest

end DequeUnderAbs
