import SplaySplit.PerturbedExteriorCompiler

/-! An exterior perturbed row with no interval contacts leaves its literal
interval restriction unchanged. Both source sides are treated exactly. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler

private theorem reverse_twice (T : DequeSplay.Tree) : reverseTree (reverseTree T) = T := by
  induction T <;> simp_all [reverseTree]

private theorem matching_quiet (m : Matching) (empty : contacts m = []) : m.before = m.after := by
  cases m with
  | done => rfl
  | single => simp [contacts] at empty
  | pair => simp [contacts] at empty

namespace Packing

theorem quiet_shape {T : BinaryTree Nat} {x lo hi : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (out : x < lo ∨ hi < x) (bounds : lo ≤ hi) (empty : hitsIn lo hi T x = []) :
    clip lo hi T = clip lo hi (p.finish T x) := by
  rcases out with low | high
  · obtain ⟨m,pre,post,_,hits⟩ := p.genuine_tape_left path bst has low bounds
    have same := matching_quiet m (hits.trans empty)
    have reversed := congrArg reverseTree (pre.symm.trans (same.trans post))
    simpa only [reverse_twice] using reversed
  · obtain ⟨m,pre,post,_,hits⟩ := p.genuine_tape_right path bst has high bounds
    exact pre.symm.trans ((matching_quiet m (hits.trans empty)).trans post)

end Packing
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.quiet_shape
