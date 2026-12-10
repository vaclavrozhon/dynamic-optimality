import Geometry.MixedDFSState
import Splay.PublicPathTarget
import Mathlib.Data.List.Basic

/-! The independently oriented word on an actual search tree and its exact
zero-based names in the dictionary. -/
namespace DequeSplit.Mixed
open BinaryTree SplayTree
variable {α : Type}

def oriented (Q:BinaryTree α) (firstRight:α→Bool) : List α :=
  match Q with
  | .nil => []
  | .node x l r => x::(if firstRight x then oriented r firstRight++oriented l firstRight
      else oriented l firstRight++oriented r firstRight)

def shape (Q:BinaryTree α) (firstRight:α→Bool) : Tree :=
  match Q with
  | .nil => .nil
  | .node x l r => .node (shape l firstRight) 0 (firstRight x) (shape r firstRight)

@[simp] theorem shape_size (Q:BinaryTree α) (f:α→Bool) : (shape Q f).size=Q.num_nodes := by
  induction Q with
  | nil => rfl
  | node x l r ih jh => simp only [shape,Tree.size,num_nodes_node,ih,jh];omega

theorem oriented_mem {Q:BinaryTree α} {f:α→Bool} {x:α} : x∈oriented Q f ↔ x∈Q := by
  induction Q with
  | nil => simp [oriented]
  | node z l r ih jh =>
    cases h:f z <;> simp [oriented,h,mem_node_iff,ih,jh,or_comm]

theorem rank_word [LinearOrder α] (Q:BinaryTree α) (bst:Q.IsBST) (f:α→Bool) (b:Nat) :
    (oriented Q f).map (fun x=>b+Q.toKeyList.idxOf x) = word (shape Q f) b := by
  induction Q generalizing b with
  | nil => rfl
  | node x l r ih jh =>
    let ks := l.toKeyList ++ x::r.toKeyList
    have rootNot:x∉l.toKeyList:=fun h=>lt_irrefl _ (lt_of_IsBST_left _ _ _ bst (mem_iff_mem_toKeyList.mpr h))
    have rid : ks.idxOf x=l.toKeyList.length := by simp [ks,List.idxOf_append_of_notMem rootNot]
    have left : (oriented l f).map (fun y=>b+ks.idxOf y)=word (shape l f) b := by
      rw [←ih (IsBST_left_of_IsBST bst) b]
      apply List.map_congr_left
      intro y m
      rw [show ks.idxOf y=l.toKeyList.idxOf y from
        List.idxOf_append_of_mem (mem_iff_mem_toKeyList.mp (oriented_mem.mp m))]
    have right : (oriented r f).map (fun y=>b+ks.idxOf y)=word (shape r f) (b+(shape l f).size+1) := by
      rw [←jh (IsBST_right_of_IsBST bst)]
      apply List.map_congr_left
      intro y m
      have yr:=gt_of_IsBST_right _ _ _ bst (oriented_mem.mp m)
      have nl:y∉l.toKeyList:=fun h=>(lt_of_IsBST_left _ _ _ bst (mem_iff_mem_toKeyList.mpr h)).asymm yr
      rw [show ks.idxOf y = l.toKeyList.length+(r.toKeyList.idxOf y+1) from by
        simp [ks,List.idxOf_append_of_notMem nl,List.idxOf_cons_ne _ yr.ne]]
      rw [shape_size,num_nodes_eq_length_toKeyList];omega
    rw [show (BinaryTree.node x l r).toKeyList=ks by simp [ks,List.append_assoc]]
    change (x::(if f x then _ else _)).map (fun y=>b+ks.idxOf y) = _
    cases h:f x <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,oriented,shape,word,
      List.map_cons,List.map_append,rid,shape_size,num_nodes_eq_length_toKeyList] at left right ⊢ <;>
      rw [left,right]

end DequeSplit.Mixed
