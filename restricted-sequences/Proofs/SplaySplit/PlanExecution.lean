import SplaySplit.CompletePlan
import SplaySplit.LoggedCompose

/-! Execute the literal full recursive plan in preorder, with original
clocks and losing bits. Its volume bound and its explicit loss sites
refer to exactly the same physical rows used by branch extraction. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

namespace CompletePlan

theorem execute {T : Tree} (plan : CompletePlan T) :
    ∀ (c : Component), c.tree = T → ∀ (t : Nat), 0 < t →
      Date.Cold c.clock (t : Int) c.tree →
      ∃ z L first, LoggedRun t [c] plan.rows T.num_nodes plan.rotations z L first := by
  induction plan with
  | empty =>
    intro c same t positive fresh
    exact ⟨0, 0, 0, .stop t [c]⟩
  | @cut T x l r present result left right ihl ihr =>
    intro c same t positive fresh
    have has : x ∈ c.tree := same.symm ▸ present
    have shape : splay c.tree x = .node x l r := by simpa only [same] using result
    let cl := c.cut false x t l r positive fresh has shape
    let cr := c.cut true x t l r positive fresh has shape
    have ltTree : cl.tree = l := by simp only [cl, Component.cut_tree, Bool.false_eq_true, ite_false]
    have rtTree : cr.tree = r := by simp only [cr, Component.cut_tree, ite_true]
    have nextPos : 0 < t + 1 := Nat.succ_pos t
    have lfresh : Date.Cold cl.clock ((t + 1 : Nat) : Int) cl.tree :=
      c.cut_cold false x t l r positive fresh has shape
    obtain ⟨zl, Ll, fl, runLeft⟩ := ihl cl ltTree (t + 1) nextPos lfresh
    have rightPos : 0 < t + 1 + l.num_nodes := by omega
    have rfresh : Date.Cold cr.clock ((t + 1 + l.num_nodes : Nat) : Int) cr.tree := by
      intro y ym
      have old := c.cut_cold true x t l r positive fresh has shape y ym
      dsimp only [cr] at ⊢
      omega
    obtain ⟨zr, Lr, fr, runRight⟩ := ihr cr rtTree (t + 1 + l.num_nodes) rightPos rfresh
    have combined := runLeft.append runRight
    have after : LoggedRun (t + 1) [cl, cr] (left.rows ++ right.rows)
        (l.num_nodes + r.num_nodes) (left.rotations + right.rotations)
        (zl + zr) (Ll + Lr) (fl + fr) := by
      simpa only [List.singleton_append] using combined
    have prefixed := LoggedRun.split t x c l r [c] [] (left.rows ++ right.rows)
      (l.num_nodes + r.num_nodes) (left.rotations + right.rotations)
      (zl + zr) (Ll + Lr) (fl + fr) positive fresh has shape (List.Perm.refl _) after
    have sizes := congrArg BinaryTree.num_nodes result
    rw [num_nodes_splay] at sizes
    simp only [BinaryTree.num_nodes] at sizes
    have count : l.num_nodes + r.num_nodes + 1 = T.num_nodes := by omega
    refine ⟨(Date.marks c.clock c.tree x).card + (zl + zr),
      (c.lossHits x).card + (Ll + Lr),
      (firstHits c.tree c.clock x).card + (fl + fr), ?_⟩
    simpa only [rows, rotations, same, count, Nat.add_assoc] using prefixed

theorem volume_by_receipts {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    (plan.rows.map (fun row => row.hits.card)).sum ≤
      21 * T.num_nodes + 4 * (ContactLog.sites plan.rows.get).card := by
  obtain ⟨z, L, first, recorded⟩ := plan.execute (Component.root T bst) rfl 1 (by decide)
    (Date.initial_fresh T)
  have separate : Separated [Component.root T bst] := by simp [Separated]
  have agree : FlagsAgree [Component.root T bst] (fun _ => false) := by
    intro c member y _
    obtain rfl := List.mem_singleton.1 member
    rfl
  have counter := recorded.loss_counter (fun _ => false) separate agree
  have sites : L = (ContactLog.sites plan.rows.get).card :=
    counter.trans (ContactLog.counter_sites plan.rows)
  have price := recorded.erase.volume T bst
  rw [plan.visits bst]
  simpa only [sites] using price

end CompletePlan
end
end SplaySplit
#print axioms SplaySplit.CompletePlan.execute
#print axioms SplaySplit.CompletePlan.volume_by_receipts
