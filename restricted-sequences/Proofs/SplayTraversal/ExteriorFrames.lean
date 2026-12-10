module
public import SplayTraversal.Historical

/-! A native linear fee for all searched ranks below EVERY remaining
query, even if never requested, together with the actual upper guards.
It handles omitted dictionary keys in a partial preorder. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {m : Nat}

noncomputable def exteriorKeys (t : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) : List Nat := by
  classical
  exact (((descend (splaySeq t w i.castSucc) (w i)).2.map Frame.key).filter
    (fun z=>decide (z<floorKey w i ∨ w i<z ∧ earlier w i z)))

theorem exterior_row {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (i : Fin m) :
    (exteriorKeys t w i).length ≤ (spineWinners (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+
      (lowRetired (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+2 := by
  classical
  apply classified_row w bst has av i _ List.filter_sublist
  intro z zm
  exact of_decide_eq_true (List.mem_filter.mp zm).2

theorem exterior_linear {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) :
    (∑i : Fin m,(exteriorKeys t w i).length) ≤ 3*t.num_nodes+4*m := by
  exact aggregate_rows w bst has av distinct _ (exterior_row w bst has av)

#print axioms exterior_linear
end SplayTraversal.Physical
