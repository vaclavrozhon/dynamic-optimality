import Splay.SearchPeel

/-! Number of actually visited BST nodes, including the requested root. -/
namespace SplaySearch
open SplayTree
variable {α : Type} [LinearOrder α]

def visits (T : BinaryTree α) : List (End×α)→Nat
  | [] => 0
  | (_,k)::w => (descend T k).2.length+1+visits (splay T k) w

end SplaySearch
