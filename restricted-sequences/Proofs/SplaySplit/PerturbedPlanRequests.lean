import SplaySplit.PerturbedPlanBranch
import SplayLaminar.Owners

/-! Annotate each actual split row with its unmodified query subtree.
These request-tree identities are purely combinatorial; the physical
row states are still the genuine post-Splay daughters in CompletePlan. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder
noncomputable section

namespace CompletePlan

def entries : {T : Tree} → CompletePlan T → List (Request × Row)
  | _, .empty => []
  | T, .cut x _ _ _ native left right =>
      (⟨x, left.queryTree, right.queryTree⟩, ⟨T, x,native.packing⟩) :: (left.entries ++ right.entries)

theorem entries_requests {T : Tree} (plan : CompletePlan T) :
    plan.entries.map Prod.fst = requests plan.queryTree := by
  induction plan with
  | empty => rfl
  | cut x l r present result left right ihl ihr =>
    simp only [entries, List.map_cons, List.map_append, queryTree, requests, ihl, ihr]

theorem entries_rows {T : Tree} (plan : CompletePlan T) :
    plan.entries.map Prod.snd = plan.rows := by
  induction plan with
  | empty => rfl
  | cut x l r present result left right ihl ihr =>
    simp only [entries, List.map_cons, List.map_append, rows, ihl, ihr]

theorem entry_agrees {T : Tree} (plan : CompletePlan T) {entry : Request × Row}
    (member : entry ∈ plan.entries) :
    entry.2.tree.toKeyList = entry.1.tree.toKeyList ∧ entry.2.source = entry.1.key := by
  induction plan with
  | empty => simp only [entries, List.not_mem_nil] at member
  | @cut T x l r present result left right ihl ihr =>
    simp only [entries, List.mem_cons, List.mem_append] at member
    rcases member with here | fromLeft | fromRight
    · subst entry
      exact ⟨(query_keys (.cut x l r present result left right)).symm, rfl⟩
    · exact ihl fromLeft
    · exact ihr fromRight

theorem entry_support {T : Tree} (plan : CompletePlan T) {entry : Request × Row}
    (member : entry ∈ plan.entries) {y : Nat} : y ∈ entry.2.tree ↔ y ∈ entry.1.tree := by
  rw [mem_iff_mem_toKeyList, mem_iff_mem_toKeyList, (plan.entry_agrees member).1]

theorem entry_request {T : Tree} (plan : CompletePlan T) {entry : Request × Row}
    (member : entry ∈ plan.entries) : entry.1 ∈ requests plan.queryTree := by
  rw [←plan.entries_requests]
  exact List.mem_map.2 ⟨entry, member, rfl⟩

/-- A skeleton is used only for the existing input-tree geometry.
Its ordinary access states must never be used as split states. -/
def skeleton {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) : Execution :=
  ⟨plan.queryTree, plan.queryTree, plan.query_bst bst, plan.query_bst bst, fun _ => Iff.rfl⟩

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.entry_support
#print axioms SplaySplit.Perturbed.CompletePlan.entries_rows
