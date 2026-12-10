import SplaySplit.PerturbedSourceOrder

/-! The static request subtree at each actual global row. Earlier
components meeting a later query subtree contain it in full. All support
and order statements concern the same literal CompletePlan row log. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder
noncomputable section
namespace CompletePlan

theorem entries_length {T : Tree} (plan : CompletePlan T) : plan.entries.length = plan.rows.length := by
  have same := congrArg List.length plan.entries_rows
  simpa only [List.length_map] using same

def entryAt {T : Tree} (plan : CompletePlan T) (i : Fin plan.rows.length) : Request × Row :=
  plan.entries.get ⟨i.val, by rw [plan.entries_length]; exact i.isLt⟩

def requestAt {T : Tree} (plan : CompletePlan T) (i : Fin plan.rows.length) := (plan.entryAt i).1

theorem entryAt_mem {T : Tree} (plan : CompletePlan T) (i : Fin plan.rows.length) :
    plan.entryAt i ∈ plan.entries := List.get_mem _ _

theorem entry_actual {T : Tree} (plan : CompletePlan T) (i : Fin plan.rows.length) :
    (plan.entryAt i).2 = plan.rows.get i := by
  have index : i.val < plan.entries.length := by rw [plan.entries_length]; exact i.isLt
  have same := congrArg (fun rs : List Row => rs[i.val]?) plan.entries_rows
  simp only [List.getElem?_map, List.getElem?_eq_getElem index,
    List.getElem?_eq_getElem i.isLt, Option.map_some] at same
  simpa only [entryAt, List.get_eq_getElem] using Option.some.inj same

theorem requestAt_mem {T : Tree} (plan : CompletePlan T) (i : Fin plan.rows.length) :
    plan.requestAt i ∈ requests plan.queryTree := plan.entry_request (plan.entryAt_mem i)

theorem source_at {T : Tree} (plan : CompletePlan T) (i : Fin plan.rows.length) :
    (plan.rows.get i).source = (plan.requestAt i).key := by
  rw [←plan.entry_actual i]
  exact (plan.entry_agrees (plan.entryAt_mem i)).2

theorem support_at {T : Tree} (plan : CompletePlan T) (i : Fin plan.rows.length) (y : Nat) :
    y ∈ (plan.rows.get i).tree ↔ y ∈ (plan.requestAt i).tree := by
  rw [←plan.entry_actual i]
  exact plan.entry_support (plan.entryAt_mem i)

theorem after_dates {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {i j : Fin plan.rows.length} (old : i < j) : Follows (plan.requestAt i) (plan.requestAt j) := by
  have pair : (plan.entries.map Prod.fst).Pairwise Follows := by
    rw [plan.entries_requests]
    exact request_order _ (plan.query_bst bst)
  have native : plan.entries.Pairwise (fun a b => Follows a.1 b.1) := List.pairwise_map.1 pair
  have index (k : Fin plan.rows.length) : k.val < plan.entries.length := by
    rw [plan.entries_length]
    exact k.isLt
  have result := List.pairwise_iff_getElem.1 native i.val j.val (index i) (index j) old
  simpa only [requestAt, entryAt, List.get_eq_getElem] using result

theorem earlier_contains {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {i j : Fin plan.rows.length} {y : Nat} (old : i < j)
    (before : y ∈ (plan.rows.get i).tree) (later : y ∈ (plan.rows.get j).tree) :
    WholeSubtree (plan.requestAt j).tree (plan.requestAt i).tree :=
  (plan.after_dates bst old).2 y ((plan.support_at i y).1 before) ((plan.support_at j y).1 later)

theorem earlier_anchor {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {i j : Fin plan.rows.length} {y anchor : Nat} (old : i < j)
    (before : y ∈ (plan.rows.get i).tree) (later : y ∈ (plan.rows.get j).tree)
    (anchored : anchor ∈ (plan.rows.get j).tree) : anchor ∈ (plan.rows.get i).tree :=
  (plan.support_at i anchor).2 ((plan.earlier_contains bst old before later).key_mem
    ((plan.support_at j anchor).1 anchored))

theorem between_future {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {j : Fin plan.rows.length} {y z : Nat} (alive : y ∈ (plan.rows.get j).tree) (onInput : z ∈ T)
    (lower : min y (plan.rows.get j).source ≤ z) (upper : z ≤ max y (plan.rows.get j).source) :
    z ∈ (plan.rows.get j).tree := by
  have whole := request_branch (plan.requestAt_mem j)
  have yl := (plan.support_at j y).1 alive
  have query := request_key (plan.requestAt j)
  have zq : z ∈ plan.queryTree := by
    rw [mem_iff_mem_toKeyList, plan.query_keys]
    exact mem_iff_mem_toKeyList.1 onInput
  rw [plan.source_at j] at lower upper
  apply (plan.support_at j z).2
  rcases le_total y (plan.requestAt j).key with before | after
  · exact whole_convex (plan.query_bst bst) whole yl query zq
      (by simpa only [min_eq_left before] using lower)
      (by simpa only [max_eq_right before] using upper)
  · exact whole_convex (plan.query_bst bst) whole query yl zq
      (by simpa only [min_eq_right after] using lower)
      (by simpa only [max_eq_left after] using upper)

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.after_dates
#print axioms SplaySplit.Perturbed.CompletePlan.earlier_anchor
#print axioms SplaySplit.Perturbed.CompletePlan.between_future
