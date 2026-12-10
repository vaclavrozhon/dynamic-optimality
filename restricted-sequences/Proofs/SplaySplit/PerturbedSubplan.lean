import SplaySplit.PerturbedRetainedFine
import SplayLaminar.RetainedTop

/-! Every complete rooted query subtree has its own literal physical
subplan. Its row log is exactly the original log filtered by its source
keys. Consequently restricting further to a retained upper set preserves
the actual row states and their multiplicities. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained Finset
noncomputable section
attribute [local instance] Classical.propDecidable
namespace CompletePlan

theorem source_in_query {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {row : Row} (member : row ∈ plan.rows) : row.source ∈ plan.queryTree := by
  rw [mem_iff_mem_toKeyList, plan.query_keys]
  exact mem_iff_mem_toKeyList.1 (plan.row_key member (plan.physical bst row member).2)

theorem filter_sources_all {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    plan.rows.filter (fun row => decide (row.source ∈ plan.queryTree)) = plan.rows :=
  List.filter_eq_self.2 (fun row member => decide_eq_true (plan.source_in_query bst member))

theorem subplan {T A : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (inside : WholeSubtree A plan.queryTree) :
    ∃ S : Tree, ∃ part : CompletePlan S, S.IsBST ∧ part.queryTree = A ∧
      part.rows = plan.rows.filter (fun row => decide (row.source ∈ A)) := by
  induction plan generalizing A with
  | empty =>
    cases inside
    exact ⟨.nil, .empty, bst, rfl, rfl⟩
  | @cut T x l r present native left right ihl ihr =>
    have after := native.packing.finish_bst native.path bst
    rw [native.result] at after
    have lb := IsBST_left_of_IsBST after
    have rb := IsBST_right_of_IsBST after
    have qb : (BinaryTree.node x left.queryTree right.queryTree).IsBST :=
      (CompletePlan.cut x l r present native left right).query_bst bst
    cases inside with
    | root =>
      exact ⟨T, .cut x l r present native left right, bst, rfl,
        (filter_sources_all (.cut x l r present native left right) bst).symm⟩
    | left child =>
      obtain ⟨S, part, ordered, query, log⟩ := ihl lb child
      have noRoot : x ∉ A := by
        intro key
        exact (lt_irrefl x) (lt_of_IsBST_left _ _ _ qb (child.key_mem key))
      have noRight : right.rows.filter (fun row => decide (row.source ∈ A)) = [] := by
        apply List.filter_eq_nil_iff.2
        intro row member yes
        have low := lt_of_IsBST_left _ _ _ qb (child.key_mem (of_decide_eq_true yes))
        have high := gt_of_IsBST_right _ _ _ qb (right.source_in_query rb member)
        omega
      refine ⟨S, part, ordered, query, ?_⟩
      simpa only [rows, List.filter_cons, decide_eq_false noRoot, Bool.false_eq_true, ite_false,
        List.filter_append, noRight, List.append_nil] using log
    | right child =>
      obtain ⟨S, part, ordered, query, log⟩ := ihr rb child
      have noRoot : x ∉ A := by
        intro key
        exact (lt_irrefl x) (gt_of_IsBST_right _ _ _ qb (child.key_mem key))
      have noLeft : left.rows.filter (fun row => decide (row.source ∈ A)) = [] := by
        apply List.filter_eq_nil_iff.2
        intro row member yes
        have high := gt_of_IsBST_right _ _ _ qb (child.key_mem (of_decide_eq_true yes))
        have low := lt_of_IsBST_left _ _ _ qb (left.source_in_query lb member)
        omega
      refine ⟨S, part, ordered, query, ?_⟩
      simpa only [rows, List.filter_cons, decide_eq_false noRoot, Bool.false_eq_true, ite_false,
        List.filter_append, noLeft, List.nil_append] using log

theorem subplan_retainedRows {T S A : Tree} (plan : CompletePlan T) (part : CompletePlan S)
    (log : part.rows = plan.rows.filter (fun row => decide (row.source ∈ A)))
    {R : Finset Nat} (within : ∀ x ∈ R, x ∈ A) : part.retainedRows R = plan.retainedRows R := by
  simp only [retainedRows, log, List.filter_filter]
  congr 1
  funext row
  by_cases kept : row.source ∈ R
  · have present := within _ kept
    simp only [decide_eq_true present, decide_eq_true kept, Bool.and_self]
  · simp only [decide_eq_false kept, Bool.false_and]

theorem subplan_retainedFine {T S A : Tree} (plan : CompletePlan T) (part : CompletePlan S)
    (log : part.rows = plan.rows.filter (fun row => decide (row.source ∈ A)))
    {R : Finset Nat} (within : ∀ x ∈ R, x ∈ A) : part.retainedFine R = plan.retainedFine R := by
  simp only [retainedFine, plan.subplan_retainedRows part log within]

theorem subplan_retainedVolume {T S A : Tree} (plan : CompletePlan T) (part : CompletePlan S)
    (log : part.rows = plan.rows.filter (fun row => decide (row.source ∈ A)))
    {R : Finset Nat} (within : ∀ x ∈ R, x ∈ A) : part.retainedVolume R = plan.retainedVolume R := by
  simp only [retainedVolume, plan.subplan_retainedRows part log within]


theorem subplan_retainedExtra {T S A : Tree} (plan : CompletePlan T) (part : CompletePlan S)
    (log : part.rows = plan.rows.filter (fun row => decide (row.source ∈ A)))
    {R : Finset Nat} (within : ∀ x ∈ R, x ∈ A) : part.retainedExtra R = plan.retainedExtra R := by
  simp only [retainedExtra,plan.subplan_retainedRows part log within]

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.subplan
#print axioms SplaySplit.Perturbed.CompletePlan.subplan_retainedFine
#print axioms SplaySplit.Perturbed.CompletePlan.subplan_retainedVolume

#print axioms SplaySplit.Perturbed.CompletePlan.subplan_retainedExtra
