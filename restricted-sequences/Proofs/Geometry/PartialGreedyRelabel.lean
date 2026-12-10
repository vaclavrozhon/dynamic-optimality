import Geometry.PartialGreedyShape

/-! All statements require the map to preserve strict comparisons only
between keys of the named finite query tree. -/
namespace DequeSplit.Fringe.Cut
open BinaryTree SplayTree
variable {α β : Type}

theorem map_keyList (Q : BinaryTree α) (f : α→β) : (Q.map f).toKeyList=Q.toKeyList.map f := by
  induction Q with
  | nil => rfl
  | node x l r il ir => simp [BinaryTree.map,BinaryTree.toKeyList,il,ir]

theorem map_preorder (Q : BinaryTree α) (f : α→β) : SplayPath.preorder (Q.map f)=(SplayPath.preorder Q).map f := by
  induction Q with
  | nil => rfl
  | node x l r il ir => simp [BinaryTree.map,SplayPath.preorder,il,ir]

theorem map_bst_on [LinearOrder α] [LinearOrder β] (Q : BinaryTree α) (f : α→β) (ord : Q.IsBST)
    (mono : ∀x∈Q.toKeyList,∀y∈Q.toKeyList,x<y→f x<f y) : (Q.map f).IsBST := by
  apply (IsBST_iff_toKeyList_sorted _).mpr
  rw [map_keyList,List.pairwise_map]
  exact ((IsBST_iff_toKeyList_sorted _).mp ord).imp_of_mem (fun {x y} hx hy hxy=>mono x hx y hy hxy)

def querySkeleton : BinaryTree α → Tree
  | .nil => .nil
  | .node _ l r => .node (querySkeleton l) 0 false (querySkeleton r)

@[simp] theorem map_skeleton (Q : BinaryTree α) (f : α→β) : querySkeleton (Q.map f)=querySkeleton Q := by
  induction Q <;> simp_all [BinaryTree.map,querySkeleton]

@[simp] theorem requests_skeleton (Q : BinaryTree Nat) : queryShape (fun _=>0) (fun _=>false) Q=querySkeleton Q := by
  induction Q <;> simp_all [querySkeleton,queryShape]

@[simp] theorem skeleton_size (Q : BinaryTree α) : (querySkeleton Q).size=Q.toKeyList.length := by
  induction Q <;> simp_all [querySkeleton,Tree.size,BinaryTree.toKeyList]; omega

#print axioms map_bst_on
end DequeSplit.Fringe.Cut
