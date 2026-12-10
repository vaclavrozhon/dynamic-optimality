import Reduction

/-! A genuine empty-to-empty stack shuffle and its geometric cost assertion. -/
namespace DequeTwoShore
open DequeHeights DequeReduction

abbrev Shores := Nat × Nat

inductive StackStep : Shores → Operation → Shores → Prop where
  | pushL (l r : Nat) : StackStep (l,r) .pushL (l+1,r)
  | pushR (l r : Nat) : StackStep (l,r) .pushR (l,r+1)
  | popL (l r : Nat) : StackStep (l+1,r) .popL (l,r)
  | popR (l r : Nat) : StackStep (l,r+1) .popR (l,r)

inductive StackRun : Shores → List Operation → Shores → Prop where
  | nil (s : Shores) : StackRun s [] s
  | cons {s t u op ops} (row : StackStep s op t) (later : StackRun t ops u) :
      StackRun s (op::ops) u

def NormalizedBound (C : Nat) : Prop :=
  ∀ p : Program, Fresh [] p → Legal [] p → p.Pairwise (fun a b => a.1 < b.1) →
    StackRun (0,0) (p.map Prod.snd) (0,0) → heightRunCost [] p ≤ C*p.length

end DequeTwoShore
