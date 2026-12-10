import SplaySplit.PerturbedCompletePlan
import SplaySplit.PerturbedLoggedCompose

/-! Execute the literal full recursive plan in preorder, with original
clocks and losing bits. Its volume bound and its explicit loss sites
refer to exactly the same physical rows used by branch extraction. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

namespace CompletePlan

theorem execute {T : Tree} (plan : CompletePlan T) :
    ∀ (c : TrackedComponent), c.tree = T → ∀ (t : Nat), 0 < t →
      Date.Cold c.clock (t : Int) c.tree →
      ∃ z L first, LoggedRun t [c] plan.rows T.num_nodes plan.rotations z plan.extra L first := by
  induction plan with
  | empty =>
    intro c same t positive fresh
    exact ⟨0, 0, 0, .stop t [c]⟩
  | @cut T x l r present native left right ihl ihr =>
    intro c same t positive fresh
    have has : x ∈ c.tree := same.symm ▸ present
    let p := native.packing
    have path : p.frames = (descend c.tree x).2 := by simpa only [same,p] using native.path
    have shape : p.finish c.tree x = .node x l r := by simpa only [same,p] using native.result
    let cl := c.cut false x t p l r positive fresh has path shape
    let cr := c.cut true x t p l r positive fresh has path shape
    have ltTree : cl.tree = l := by simp only [cl, TrackedComponent.cut_tree, Bool.false_eq_true, ite_false]
    have rtTree : cr.tree = r := by simp only [cr, TrackedComponent.cut_tree, ite_true]
    have nextPos : 0 < t + 1 := Nat.succ_pos t
    have lfresh : Date.Cold cl.clock ((t + 1 : Nat) : Int) cl.tree :=
      c.cut_cold false x t p l r positive fresh has path shape
    obtain ⟨zl, Ll, fl, runLeft⟩ := ihl cl ltTree (t + 1) nextPos lfresh
    have rightPos : 0 < t + 1 + l.num_nodes := by omega
    have rfresh : Date.Cold cr.clock ((t + 1 + l.num_nodes : Nat) : Int) cr.tree := by
      intro y ym
      have old := c.cut_cold true x t p l r positive fresh has path shape y ym
      dsimp only [cr] at ⊢
      omega
    obtain ⟨zr, Lr, fr, runRight⟩ := ihr cr rtTree (t + 1 + l.num_nodes) rightPos rfresh
    have combined := runLeft.append runRight
    have after : LoggedRun (t + 1) [cl, cr] (left.rows ++ right.rows)
        (l.num_nodes + r.num_nodes) (left.rotations + right.rotations)
        (zl + zr) (left.extra + right.extra) (Ll + Lr) (fl + fr) := by
      simpa only [List.singleton_append] using combined
    have prefixed := LoggedRun.split t x c p l r [c] [] (left.rows ++ right.rows)
      (l.num_nodes + r.num_nodes) (left.rotations + right.rotations)
      (zl + zr) (left.extra + right.extra) (Ll + Lr) (fl + fr) positive fresh has path shape (List.Perm.refl _) after
    have sizes := congrArg List.length (native.packing.finish_keys native.path)
    rw [native.result] at sizes
    simp only [toKeyList,List.length_cons,List.length_append,List.length_nil,
      ←num_nodes_eq_length_toKeyList] at sizes
    have count : l.num_nodes + r.num_nodes + 1 = T.num_nodes := by omega
    refine ⟨(Date.marks c.clock c.tree x).card + (zl + zr),
      (c.lossHits x).card + (Ll + Lr),
      (firstHits c.tree c.clock x).card + (fl + fr), ?_⟩
    simpa only [rows, rotations, extra,p, same, count, Nat.add_assoc] using prefixed

theorem extra_rows {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    (plan.rows.map (fun row => row.packing.extra)).sum = plan.extra := by
  obtain ⟨z,L,first,recorded⟩ := plan.execute (TrackedComponent.root T bst) rfl 1
    (by decide) (Date.initial_fresh T)
  exact recorded.extra_sum

theorem volume_by_receipts {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    (plan.rows.map (fun row => row.hits.card)).sum ≤
      42 * T.num_nodes + 8 * (ContactLog.sites plan.rows.get).card + plan.extra := by
  obtain ⟨z, L, first, recorded⟩ := plan.execute (TrackedComponent.root T bst) rfl 1 (by decide)
    (Date.initial_fresh T)
  have separate : Separated [TrackedComponent.root T bst] := by simp [Separated]
  have agree : FlagsAgree [TrackedComponent.root T bst] (fun _ => false) := by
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
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.execute
#print axioms SplaySplit.Perturbed.CompletePlan.volume_by_receipts
#print axioms SplaySplit.Perturbed.CompletePlan.extra_rows
