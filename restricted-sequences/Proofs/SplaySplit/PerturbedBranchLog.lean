import SplaySplit.PerturbedKeyBranch
import SplaySplit.PerturbedSourceOrder
import SplaySplit.SublistIndex
import SplaySplit.PerturbedLossCones

/-! One literal physical branch with its original global dates. Every
global row whose component contains the anchor is represented. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

structure BranchLog {n : Nat} (rows : Fin n → Row) (anchor : Nat) where
  length : Nat
  branch : BranchTrace length
  date : Fin length → Fin n
  increasing : StrictMono date
  row_eq : ∀ i, rows (date i) = ⟨branch.tree i.castSucc, branch.query i,branch.packing i⟩
  complete : ∀ k, anchor ∈ (rows k).tree → ∃ i, date i = k

namespace BranchLog
variable {n : Nat} {rows : Fin n → Row} {anchor : Nat} (B : BranchLog rows anchor)

theorem seen (i : Fin B.length) (y : Nat) :
    B.branch.Seen i y ↔ y ∈ (rows (B.date i)).hits := by
  simp only [B.row_eq, BranchTrace.Seen, Row.hits, List.mem_toFinset]

theorem lost (i : Fin B.length) (y : Nat) :
    B.branch.Lost i y ↔
      y ∈ (rows (B.date i)).packing.losses := by
  rw [B.row_eq]
  rfl

theorem contact {a v : Fin n} {y : Nat} (c : ContactLog.Contact rows a v y)
    {i j : Fin B.length} (ad : B.date i = a) (vd : B.date j = v) :
    B.branch.Contact i j y := by
  refine ⟨B.increasing.lt_iff_lt.1 (by rw [ad, vd]; exact c.lt), ?_, ?_, ?_⟩
  · apply (B.seen i y).2
    simpa only [ad] using c.first
  · apply (B.seen j y).2
    simpa only [vd] using c.second
  · intro k ik kj hit
    have globalHit := (B.seen k y).1 hit
    apply c.missed (B.date k) (by rw [←ad]; exact B.increasing ik)
      (by rw [←vd]; exact B.increasing kj) globalHit

end BranchLog

namespace CompletePlan

theorem branch_log {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {anchor : Nat} (has : anchor ∈ T) : Nonempty (BranchLog plan.rows.get anchor) := by
  obtain ⟨m, H, start, last, log⟩ := plan.key_branch bst has
  let small : Fin (m + 1) → Row := fun i => ⟨H.tree i.castSucc, H.query i,H.packing i⟩
  have sub : (List.ofFn small).Sublist (List.ofFn plan.rows.get) := by
    rw [List.ofFn_get]
    change H.physicalRows.Sublist plan.rows
    rw [log]
    exact List.filter_sublist
  obtain ⟨date, mono, equal⟩ := ofFn_sublist_indices small plan.rows.get sub
  refine ⟨⟨m + 1, H, date, mono, fun i => (equal i).symm, ?_⟩⟩
  intro k alive
  have member : plan.rows.get k ∈ H.physicalRows := by
    rw [log]
    exact List.mem_filter.2 ⟨List.get_mem _ _, decide_eq_true alive⟩
  obtain ⟨i, eq⟩ := List.mem_ofFn.1 member
  refine ⟨i, plan.rows_injective bst ?_⟩
  exact (equal i).symm.trans eq

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchLog.contact
#print axioms SplaySplit.Perturbed.CompletePlan.branch_log
