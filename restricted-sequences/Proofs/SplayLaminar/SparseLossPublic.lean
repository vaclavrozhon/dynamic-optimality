import SplayLaminar.SparseLossPublicBridge
import SplayLaminar.SparseLossLinear
import SplayLaminar.PublicAvoidance

/-! The original arbitrary-key partial traversal, with an independent
initial dictionary containing every requested key. Its exact asymptotic
cost equals the size of the union of the static initial search paths. -/
namespace SplayTraversal.Sparse
open BinaryTree SplayTree SplayPath SplayTraversal.Public SplayTraversal.Pattern
open SplayLaminar.Preorder
noncomputable section

theorem ordinary_partial_preorder_linear : ∃C:Nat,∀{α:Type}[LinearOrder α] (P Q:BinaryTree α),
    P.IsBST → Q.IsBST → (∀x∈Q,x∈P) →
    VisitCost P (preorder Q) ≤ C*((footprint P (preorder Q)).card+Q.num_nodes) := by
  obtain ⟨C,price⟩:=PartialExecution.sparse_linear
  exact ⟨C,fun P Q pb qb has=>partial_preorder_from_rows price P Q pb qb has⟩

theorem ordinary_partial_avoiding_tight : ∃C:Nat,∀{α:Type}[LinearOrder α] (P:BinaryTree α) (w:List α),
    P.IsBST → w.Nodup → Avoids w → (∀x∈w,x∈P) →
    (footprint P w).card ≤ VisitCost P w ∧ VisitCost P w ≤ C*(footprint P w).card ∧
    splay.sequence_cost P w.get + w.length = (VisitCost P w : ℝ) := by
  obtain ⟨C,bill⟩:=PartialExecution.sparse_linear
  exact ⟨2*C,fun P w bst nodup avoids has=>partial_avoiding_from_rows bill P w bst nodup avoids has⟩

theorem ordinary_partial_avoiding_linear : ∃C:Nat,∀{α:Type}[LinearOrder α] (P:BinaryTree α) (w:List α),
    P.IsBST → w.Nodup → Avoids w → (∀x∈w,x∈P) →
    splay.sequence_cost P w.get + w.length ≤ (C*(footprint P w).card:Nat) := by
  obtain ⟨C,price⟩:=ordinary_partial_avoiding_tight
  refine ⟨C,fun P w bst nodup av has=>?_⟩
  obtain ⟨_,bill,eq⟩:=price P w bst nodup av has
  rw [eq]
  exact_mod_cast bill

theorem ordinary_partial_preorder_tight : ∃C:Nat,∀{α:Type}[LinearOrder α] (P Q:BinaryTree α),
    P.IsBST → Q.IsBST → (∀x∈Q,x∈P) →
    let w:=preorder Q
    (footprint P w).card ≤ VisitCost P w ∧ VisitCost P w ≤ C*(footprint P w).card ∧
    splay.sequence_cost P w.get + w.length = (VisitCost P w : ℝ) := by
  obtain ⟨C,price⟩:=ordinary_partial_avoiding_tight
  refine ⟨C,fun P Q pb qb has=>?_⟩
  exact price P (preorder Q) pb ((preorder_perm Q).nodup_iff.2 ((IsBST_iff_toKeyList_sorted _).1 qb).nodup)
    (preorder_avoids Q qb) (fun x xm=>has x (mem_iff_mem_toKeyList.2 ((preorder_perm Q).mem_iff.1 xm)))

#print axioms ordinary_partial_preorder_tight
#print axioms ordinary_partial_avoiding_tight
#print axioms ordinary_partial_avoiding_linear
end
end SplayTraversal.Sparse
