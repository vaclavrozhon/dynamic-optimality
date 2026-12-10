import Geometry.IntervalPhaseBound

namespace DequeSplit.IntervalPhases
open DequeHeights DequePathSearch
noncomputable section
abbrev shift (b:Nat) (w:List Nat) := w.map (b+·)
structure Local (C n:Nat) (w:List Nat) : Prop where
  legal : ∀i∈w,i<n
  fee : ∀t:Int,∀xs:List Int,xs.length=n → Below t xs → searchCost t xs w≤C*n

def Local.silent (C n:Nat) : Local C n [] :=
  ⟨fun _ m=>by contradiction,fun _ _ _ _=>by simp [searchCost]⟩

end
end DequeSplit.IntervalPhases
