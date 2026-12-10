import SplaySplit.PerturbedCompletePlan
import SplaySplit.PerturbedPrepend

/-! Extract the real ancestral branch ending just before a key is split.
Rows in other components cannot contact the key. The recorded branch is
therefore the whole global history relevant to its consecutive contacts. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
def zero (T : Tree) (bst : T.IsBST) : BranchTrace 0 where
  tree := fun _ => T
  query := Fin.elim0
  packing := Fin.elim0
  path := fun i => Fin.elim0 i
  initial_bst := bst
  present := fun i => Fin.elim0 i
  split := fun i => Fin.elim0 i

@[simp] theorem zero_physicalRows (T : Tree) (bst : T.IsBST) :
    (zero T bst).physicalRows = [] := rfl
end BranchTrace

namespace CompletePlan

def spineRows : {T : Tree} → CompletePlan T → Nat → List Row
  | _, .empty, _ => []
  | T, .cut x _ _ _ native left right, z =>
      if z = x then [] else ⟨T, x,native.packing⟩ :: (if z < x then left.spineRows z else right.spineRows z)

def terminal : {T : Tree} → CompletePlan T → Nat → Tree
  | _, .empty, _ => .nil
  | T, .cut x _ _ _ native left right, z =>
      if z = x then T else if z < x then left.terminal z else right.terminal z

/-- The actual plan used when the terminal key itself is deleted. -/
def terminalPacking : {T : Tree} → CompletePlan T → Nat → Packing Nat
  | _, .empty, _ => .done
  | _, .cut x _ _ _ native left right, z =>
      if z = x then native.packing else
        if z < x then left.terminalPacking z else right.terminalPacking z

theorem row_key {T : Tree} (plan : CompletePlan T) {row : Row} (member : row ∈ plan.rows)
    {y : Nat} (key : y ∈ row.tree) : y ∈ T := by
  induction plan with
  | empty => simp [rows] at member
  | @cut T x l r present native left right ihl ihr =>
    simp only [rows, List.mem_cons, List.mem_append] at member
    rcases member with here | fromLeft | fromRight
    · subst row
      exact key
    · exact (native.packing.finish_member native.path).1 (native.result ▸ Mem.left (ihl fromLeft))
    · exact (native.packing.finish_member native.path).1 (native.result ▸ Mem.right (ihr fromRight))

theorem filter_absent {T : Tree} (plan : CompletePlan T) {z : Nat} (absent : z ∉ T) :
    plan.rows.filter (fun row => decide (z ∈ row.tree)) = [] := by
  apply List.filter_eq_nil_iff.2
  intro row member
  intro hit
  exact absent (plan.row_key member (of_decide_eq_true hit))

theorem branch {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) {z : Nat} (has : z ∈ T) :
    ∃ n, ∃ H : BranchTrace n, H.tree 0 = T ∧ H.physicalRows = plan.spineRows z ∧
      H.tree (Fin.last n) = plan.terminal z ∧ z ∈ H.tree (Fin.last n) := by
  induction plan with
  | empty => exact (not_mem_nil z has).elim
  | @cut T x l r present native left right ihl ihr =>
    by_cases same : z = x
    · refine ⟨0, BranchTrace.zero T bst, rfl, ?_, ?_, has⟩
      · simp only [BranchTrace.zero_physicalRows, spineRows, ite_eq_left same]
      · simp only [terminal, ite_eq_left same, BranchTrace.zero]
    · have after := native.packing.finish_bst native.path bst
      rw [native.result] at after
      have alive : z ∈ BinaryTree.node x l r := native.result ▸ ((native.packing.finish_member native.path).2 has)
      by_cases before : z < x
      · have member : z ∈ l := by
          rcases mem_node_iff.1 alive with eq | yes | no
          · exact (same eq).elim
          · exact yes
          · have := gt_of_IsBST_right _ _ _ after no
            omega
        obtain ⟨n, H, start, recorded, finish, survive⟩ := ihl (IsBST_left_of_IsBST after) member
        let grown := H.cons T x native.packing native.path bst present ⟨l, r, native.result, .inl start⟩
        refine ⟨n + 1, grown, rfl, ?_, ?_, ?_⟩
        · simpa only [grown, BranchTrace.cons_physicalRows, spineRows, ite_eq_right same,
            ite_eq_left before, recorded]
        · simpa only [grown, ←Fin.succ_last, BranchTrace.cons_tree_succ, terminal,
            ite_eq_right same, ite_eq_left before] using finish
        · simpa only [grown, ←Fin.succ_last, BranchTrace.cons_tree_succ] using survive
      · have member : z ∈ r := by
          rcases mem_node_iff.1 alive with eq | no | yes
          · exact (same eq).elim
          · have := lt_of_IsBST_left _ _ _ after no
            omega
          · exact yes
        obtain ⟨n, H, start, recorded, finish, survive⟩ := ihr (IsBST_right_of_IsBST after) member
        let grown := H.cons T x native.packing native.path bst present ⟨l, r, native.result, .inr start⟩
        refine ⟨n + 1, grown, rfl, ?_, ?_, ?_⟩
        · simpa only [grown, BranchTrace.cons_physicalRows, spineRows, ite_eq_right same,
            ite_eq_right before, recorded]
        · simpa only [grown, ←Fin.succ_last, BranchTrace.cons_tree_succ, terminal,
            ite_eq_right same, ite_eq_right before] using finish
        · simpa only [grown, ←Fin.succ_last, BranchTrace.cons_tree_succ] using survive

/-- Filtering the full log for components containing `z` leaves exactly
its ancestral branch and its own final row. No contact with `z` is omitted. -/
theorem live_rows {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) {z : Nat} (has : z ∈ T) :
    plan.rows.filter (fun row => decide (z ∈ row.tree)) =
      plan.spineRows z ++ [⟨plan.terminal z, z,plan.terminalPacking z⟩] := by
  induction plan with
  | empty => exact (not_mem_nil z has).elim
  | @cut T x l r present native left right ihl ihr =>
    have after := native.packing.finish_bst native.path bst
    rw [native.result] at after
    have alive : z ∈ BinaryTree.node x l r := native.result ▸ ((native.packing.finish_member native.path).2 has)
    have lbad (notBefore : ¬z < x) : z ∉ l := fun key =>
      notBefore (lt_of_IsBST_left _ _ _ after key)
    have rbad (notAfter : ¬x < z) : z ∉ r := fun key =>
      notAfter (gt_of_IsBST_right _ _ _ after key)
    simp only [rows, List.filter_cons, decide_eq_true has, ite_true, List.filter_append]
    by_cases same : z = x
    · have ln : z ∉ l := lbad (by omega)
      have rn : z ∉ r := rbad (by omega)
      rw [left.filter_absent ln, right.filter_absent rn]
      subst z
      simp only [List.nil_append, spineRows, terminal,terminalPacking, ite_true]
    · by_cases before : z < x
      · have yes : z ∈ l := by
          rcases mem_node_iff.1 alive with eq | yes | no
          · exact (same eq).elim
          · exact yes
          · have := gt_of_IsBST_right _ _ _ after no
            omega
        have no : z ∉ r := rbad (by omega)
        simp only [ihl (IsBST_left_of_IsBST after) yes, right.filter_absent no,
          List.append_nil, spineRows, terminal,terminalPacking, ite_eq_right same, ite_eq_left before, List.cons_append]
      · have yes : z ∈ r := by
          rcases mem_node_iff.1 alive with eq | no | yes
          · exact (same eq).elim
          · have := lt_of_IsBST_left _ _ _ after no
            omega
          · exact yes
        have no : z ∉ l := lbad before
        simp only [left.filter_absent no, ihr (IsBST_right_of_IsBST after) yes,
          List.nil_append, spineRows, terminal,terminalPacking, ite_eq_right same, ite_eq_right before, List.cons_append]

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.branch
#print axioms SplaySplit.Perturbed.CompletePlan.live_rows
