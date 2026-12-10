import Geometry.PartialGreedyShape
import SplayLaminar.GeometricIndex

/-! Inorder ranks of an executed generalized split program in the common
geometric partition. A retained pivot keeps its original dictionary rank. -/
namespace DequeSplit
open BinaryTree SplayTree
open SplayLaminar.Preorder.Retained (Top)

def Tree.rankShape : Tree → Nat → BinaryTree Nat
  | .nil, _ => .nil
  | .node l _ _ r, b => .node (b+l.size) (l.rankShape b) (r.rankShape (b+l.size+1))

@[simp] theorem Tree.rankShape_num (T : Tree) (b : Nat) : (T.rankShape b).num_nodes=T.size := by
  induction T generalizing b <;> simp_all [rankShape,size,BinaryTree.num_nodes] <;> omega

theorem Tree.rankShape_keys (T : Tree) (b : Nat) : (T.rankShape b).toKeyList=List.range' b T.size := by
  induction T generalizing b with
  | nil => rfl
  | node l s d r il ir =>
    simp only [rankShape,BinaryTree.toKeyList,il,ir,size]
    rw [show l.size+1+r.size=l.size+(r.size+1) by omega, ←List.range'_append]
    simp [List.range'_succ]

theorem Tree.rankShape_bst (T : Tree) (b : Nat) : (T.rankShape b).IsBST := by
  rw [IsBST_iff_toKeyList_sorted,rankShape_keys]
  exact List.pairwise_lt_range'

theorem Tree.rankShape_mem (T : Tree) (b y : Nat) : y∈T.rankShape b ↔ b≤y ∧ y<b+T.size := by
  rw [mem_iff_mem_toKeyList,rankShape_keys,List.mem_range'_1]

theorem Tree.rankShape_preorder (T : Tree) (b : Nat) :
    SplayPath.preorder (T.rankShape b)=T.preorder b := by
  induction T generalizing b <;> simp_all [rankShape,SplayPath.preorder,preorder]

namespace Fringe.Cut

def rankTop : Cut → Nat → BinaryTree Nat
  | .empty,_ | .port _ _ _ _,_ => .nil
  | .node l _ _ r,b => .node (b+l.fine.size) (l.rankTop b) (r.rankTop (b+l.fine.size+1))

theorem rankTop_top (F : Cut) (b : Nat) : Top (F.rankTop b) (F.fine.rankShape b) := by
  induction F generalizing b with
  | empty | port => exact .empty _
  | node l s d r il ir => exact .grow (il b) (ir _)

@[simp] theorem rankTop_num (F : Cut) (b : Nat) : (F.rankTop b).num_nodes=F.high.size := by
  induction F generalizing b <;> simp_all [rankTop,high,Tree.size,BinaryTree.num_nodes] <;> omega

theorem rankTop_preorder (F : Cut) (b : Nat) : SplayPath.preorder (F.rankTop b)=F.requests b := by
  induction F generalizing b <;> simp_all [rankTop,requests,SplayPath.preorder]

theorem realize_top (T : Tree) (b : Nat) (U : BinaryTree Nat) (h : Top U (T.rankShape b)) :
    ∃ F : Cut, F.fine=T ∧ F.rankTop b=U := by
  induction T generalizing b U with
  | nil => cases h; exact ⟨.empty,rfl,rfl⟩
  | node l s d r il ir =>
    cases h with
    | empty => exact ⟨.port l s d r,rfl,rfl⟩
    | grow hl hr =>
      obtain ⟨L,hL,uL⟩:=il b _ hl
      obtain ⟨R,hR,uR⟩:=ir _ _ hr
      exact ⟨.node L s d R,by simp [fine,hL,hR],by simp [rankTop,hL,uL,uR]⟩

end Fringe.Cut
end DequeSplit
