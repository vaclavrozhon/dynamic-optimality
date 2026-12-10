import SplaySplit.PerturbedSubplan
import SplaySplit.PerturbedPlanExecution
import SplayLaminar.GeometricBands

/-! Exact source and physical-volume partitions for the geometric query
pieces. The physical row weights are arbitrary: no ordinary access states
or date costs enter these identities. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained Finset
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem mass_indicator {Q U : Tree} (bst : Q.IsBST) (top : Top U Q) (x value : Nat) :
    mass (fun y => if y = x then value else 0) U = if x ∈ U then value else 0 := by
  rw [←key_mass _ bst top]
  simp [keys_mem]

theorem geometric_key_partition (Q : Tree) (bst : Q.IsBST) (x : Nat) (present : x ∈ Q)
    (value : Nat) :
    ((all Q).map (fun p => if x ∈ keys p.top then value else 0)).sum = value := by
  have raw := parts_mass (Nat.log base Q.num_nodes) Q (fun y => if y = x then value else 0)
  change ((all Q).map (fun p => mass (fun y => if y = x then value else 0) p.top)).sum = _ at raw
  have agree : (all Q).map (fun p => mass (fun y => if y = x then value else 0) p.top) =
      (all Q).map (fun p => if x ∈ keys p.top then value else 0) := by
    apply List.map_congr_left
    intro p member
    have cert := (parts_spec _ Q (all_cap Q) member).1
    simpa only [keys_mem] using
      mass_indicator (subtree_ordered cert.whole bst) cert.kept x value
  rw [agree, mass_indicator bst (Top.self _) x value, ite_eq_left present] at raw
  exact raw

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem filter_sum_cons (row : Row) (rest : List Row) (p : Row → Bool) (weight : Row → Nat) :
    (((row :: rest).filter p).map weight).sum =
      (if p row then weight row else 0) + ((rest.filter p).map weight).sum := by
  by_cases yes : p row = true <;> simp [yes]

theorem geometric_rows_partition (Q : Tree) (bst : Q.IsBST) (rows : List Row)
    (sources : ∀ row ∈ rows, row.source ∈ Q) (weight : Row → Nat) :
    ((all Q).map (fun p =>
      ((rows.filter (fun row => decide (row.source ∈ keys p.top))).map weight).sum)).sum =
        (rows.map weight).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have one := geometric_key_partition Q bst row.source (sources row (.head _)) (weight row)
    have tail := ih (fun next member => sources next (.tail _ member))
    have agree :
        (all Q).map (fun p =>
          (((row :: rest).filter (fun row => decide (row.source ∈ keys p.top))).map weight).sum) =
        (all Q).map (fun p =>
          (if row.source ∈ keys p.top then weight row else 0) +
            ((rest.filter (fun row => decide (row.source ∈ keys p.top))).map weight).sum) := by
      apply List.map_congr_left
      intro p _
      simpa only [decide_eq_true_eq] using
        filter_sum_cons row rest (fun row => decide (row.source ∈ keys p.top)) weight
    rw [agree, sum_map_add, one, tail]
    rfl

namespace CompletePlan

theorem geometric_volume_partition {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    ((all plan.queryTree).map (fun p => plan.retainedVolume (keys p.top))).sum =
      (plan.rows.map (fun row => row.hits.card)).sum :=
  geometric_rows_partition plan.queryTree (plan.query_bst bst) plan.rows
    (fun _ member => plan.source_in_query bst member) (fun row => row.hits.card)

theorem geometric_population_partition {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    ((all plan.queryTree).map (fun p => (keys p.top).card)).sum = T.num_nodes := by
  have cv : (all plan.queryTree).map (fun p => (keys p.top).card) =
      (all plan.queryTree).map (fun p => mass (fun _ => 1) p.top) := by
    apply List.map_congr_left
    intro p member
    have cert := (parts_spec _ plan.queryTree (all_cap _) member).1
    exact size_mass (subtree_ordered cert.whole (plan.query_bst bst)) cert.kept
  rw [cv, all, parts_mass, ←size_mass (plan.query_bst bst) (Top.self _)]
  change plan.queryTree.toKeyList.toFinset.card = T.num_nodes
  rw [plan.query_keys, List.toFinset_card_of_nodup ((IsBST_iff_toKeyList_sorted T).1 bst).nodup,
    ←num_nodes_eq_length_toKeyList]


/-- Source-piece partition shares one actual extra budget across all pieces. -/
theorem geometric_extra_partition {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    ((all plan.queryTree).map (fun p => plan.retainedExtra (keys p.top))).sum = plan.extra := by
  have exact := geometric_rows_partition plan.queryTree (plan.query_bst bst) plan.rows
    (fun _ member => plan.source_in_query bst member) (fun row => row.packing.extra)
  exact exact.trans (plan.extra_rows bst)

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.geometric_rows_partition
#print axioms SplaySplit.Perturbed.CompletePlan.geometric_volume_partition
#print axioms SplaySplit.Perturbed.CompletePlan.geometric_population_partition

#print axioms SplaySplit.Perturbed.CompletePlan.geometric_extra_partition
