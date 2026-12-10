module
public import SplayTraversal.Hits
import Mathlib.Tactic

/-! The ordinary input is literally a BST. A preorder row stores its
unmodified input subtree, not the current physical Splay shape. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary

structure Request where
  key : Nat
  left : BinaryTree Nat
  right : BinaryTree Nat
  deriving Inhabited

def Request.tree (x : Request) : BinaryTree Nat := .node x.key x.left x.right

def requests : BinaryTree Nat → List Request
  | .nil => []
  | .node k l r => ⟨k,l,r⟩ :: (requests l ++ requests r)

theorem request_key (v : Request) : v.key∈v.tree := Mem.here

theorem request_branch {Q : BinaryTree Nat} {v : Request} (mem : v∈requests Q) :
    WholeSubtree v.tree Q := by
  induction Q with
  | nil => simp [requests] at mem
  | node p l r il ir =>
    rcases List.mem_cons.1 mem with eq|rest
    · subst v;exact .root
    rcases List.mem_append.1 rest with h|h
    · exact .left (il h)
    · exact .right (ir h)

theorem request_in {Q : BinaryTree Nat} {v : Request} (mem : v∈requests Q) :
    v.key∈Q := (request_branch mem).key_mem (request_key v)

theorem key_in_requests {Q : BinaryTree Nat} {x : Nat} (mem : x∈Q) :
    ∃v∈requests Q,v.key=x := by
  induction Q with
  | nil => exact (not_mem_nil x mem).elim
  | node p l r il ir =>
    rcases mem_node_iff.1 mem with e|here|here
    · subst p
      exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨v,vm,eq⟩ := il here
      exact ⟨v,List.mem_cons_of_mem _ (List.mem_append_left _ vm),eq⟩
    · obtain ⟨v,vm,eq⟩ := ir here
      exact ⟨v,List.mem_cons_of_mem _ (List.mem_append_right _ vm),eq⟩

theorem trans_whole {A B C : BinaryTree Nat} (ab : WholeSubtree A B) (bc : WholeSubtree B C) :
    WholeSubtree A C := by
  induction bc with
  | root => exact ab
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem whole_convex {Q A : BinaryTree Nat} (bst : Q.IsBST) (sub : WholeSubtree A Q)
    {x y z : Nat} (xm : x∈A) (zm : z∈A) (ym : y∈Q) (xy : x≤y) (yz : y≤z) : y∈A := by
  induction sub with
  | root => exact ym
  | @left k l r _ ih =>
    have zk := lt_of_IsBST_left _ _ _ bst (‹WholeSubtree A l›.key_mem zm)
    rcases mem_node_iff.1 ym with eq|yl|yr
    · omega
    · exact ih (IsBST_left_of_IsBST bst) yl
    · have := gt_of_IsBST_right _ _ _ bst yr;omega
  | @right k l r _ ih =>
    have kx := gt_of_IsBST_right _ _ _ bst (‹WholeSubtree A r›.key_mem xm)
    rcases mem_node_iff.1 ym with eq|yl|yr
    · omega
    · have := lt_of_IsBST_left _ _ _ bst yl;omega
    · exact ih (IsBST_right_of_IsBST bst) yr

def Follows (a b : Request) : Prop :=
  a.key∉b.tree ∧ (∀x,x∈a.tree→x∈b.tree→WholeSubtree b.tree a.tree)

theorem request_order (Q : BinaryTree Nat) (bst : Q.IsBST) : (requests Q).Pairwise Follows := by
  induction Q with
  | nil => exact .nil
  | node k l r il ir =>
    apply List.pairwise_cons.2
    constructor
    · intro b bm
      rcases List.mem_append.1 bm with h|h
      · have sub := request_branch h
        exact ⟨fun mem=>(lt_irrefl k) (lt_of_IsBST_left _ _ _ bst (sub.key_mem mem)),
          fun _ _ _=>.left sub⟩
      · have sub := request_branch h
        exact ⟨fun mem=>(lt_irrefl k) (gt_of_IsBST_right _ _ _ bst (sub.key_mem mem)),
          fun _ _ _=>.right sub⟩
    · apply List.pairwise_append.2
      refine ⟨il (IsBST_left_of_IsBST bst),ir (IsBST_right_of_IsBST bst),?_⟩
      intro a am b bm
      have inL := request_branch am
      have inR := request_branch bm
      have never {x : Nat} (xl : x∈a.tree) (xr : x∈b.tree) : False :=
        (lt_asymm (lt_of_IsBST_left _ _ _ bst (inL.key_mem xl))
          (gt_of_IsBST_right _ _ _ bst (inR.key_mem xr)))
      exact ⟨never (request_key a),fun _ xl xr=>(never xl xr).elim⟩

#print axioms request_order
end SplayLaminar.Preorder
