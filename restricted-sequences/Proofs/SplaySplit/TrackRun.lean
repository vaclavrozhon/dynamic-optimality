import SplaySplit.TrackedRun

/-! Every genuine chronological split forest can carry the checked
lineages. This converse to erasure rules out restricting the volume
estimate to specially chosen or merely hypothetical branch histories. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

theorem track_run {t F m a z}
    (run : TraversalReview.SplaySplit.Run t F m a z) :
    ∀ G : List Component, (G.map Component.erase).Perm F →
      (∀ c ∈ G, Date.Cold c.clock (t : Int) c.tree) → 0 < t →
      ∃ L first, Run t G m a z L first := by
  classical
  induction run with
  | stop t F =>
    intro G _ _ _
    exact ⟨0, 0, .stop t G⟩
  | split t x T l r h F rest m a z choose present result next ih =>
    intro G perm cold positive
    have old : (T, h) ∈ G.map Component.erase :=
      perm.mem_iff.2 (choose.mem_iff.2 List.mem_cons_self)
    obtain ⟨c, cm, erases⟩ := List.mem_map.1 old
    have tree : c.tree = T := congrArg Prod.fst erases
    have clock : c.clock = h := congrArg Prod.snd erases
    let remaining := G.erase c
    have selected : G.Perm (c :: remaining) := List.perm_cons_erase cm
    have remainder : (remaining.map Component.erase).Perm rest := by
      have both := (selected.map Component.erase).symm.trans (perm.trans choose)
      simpa only [List.map_cons, erases, List.perm_cons] using both
    have has : x ∈ c.tree := by simpa only [tree] using present
    have shape : splay c.tree x = .node x l r := by simpa only [tree] using result
    have fresh := cold c cm
    let left := c.cut false x t l r positive fresh has shape
    let right := c.cut true x t l r positive fresh has shape
    have children : ((left :: right :: remaining).map Component.erase).Perm
        ((l, Date.paint h (t : Int) T x) :: (r, Date.paint h (t : Int) T x) :: rest) := by
      simpa only [left, right, List.map_cons, Component.erase, Component.cut_tree,
        Component.cut_clock, Bool.false_eq_true, ite_false, ite_true, tree, clock] using
          (remainder.cons (r, Date.paint h (t : Int) T x)).cons (l, Date.paint h (t : Int) T x)
    have childCold : ∀ d ∈ left :: right :: remaining,
        Date.Cold d.clock ((t + 1 : Nat) : Int) d.tree := by
      intro d member
      rcases List.mem_cons.1 member with atLeft | tail
      · subst d
        exact c.cut_cold false x t l r positive fresh has shape
      rcases List.mem_cons.1 tail with atRight | other
      · subst d
        exact c.cut_cold true x t l r positive fresh has shape
      · have original : d ∈ G := List.mem_of_mem_erase other
        intro y ym
        have before := cold d original y ym
        exact before.trans (by omega)
    obtain ⟨L, first, tracked⟩ := ih (left :: right :: remaining) children childCold (by omega)
    refine ⟨(c.lossHits x).card + L, (firstHits c.tree c.clock x).card + first, ?_⟩
    have step := Run.split t x c l r G remaining m a z L first positive fresh has shape selected tracked
    simpa only [tree, clock] using step

/-- The native arbitrary-interleaving forest, with no extra history
hypotheses, admits the volume bound with its operational last-loss count. -/
theorem actual_volume (P : BinaryTree Nat) (bst : P.IsBST) {m a z : Nat}
    (run : TraversalReview.SplaySplit.Run 1 [(P, Date.initial P)] m a z) :
    ∃ L first, Run 1 [Component.root P bst] m a z L first ∧
      a + m ≤ 21 * P.num_nodes + 4 * L := by
  have erase : ([Component.root P bst].map Component.erase).Perm [(P, Date.initial P)] := by
    change [(P, Date.initial P)].Perm [(P, Date.initial P)]
    exact .refl _
  have cold : ∀ c ∈ [Component.root P bst], Date.Cold c.clock (1 : Int) c.tree := by
    intro c member
    obtain rfl := List.mem_singleton.1 member
    exact Date.initial_fresh P
  obtain ⟨L, first, tracked⟩ := track_run run [Component.root P bst] erase cold (by decide)
  exact ⟨L, first, tracked, tracked.volume P bst⟩

end
end SplaySplit
#print axioms SplaySplit.track_run
#print axioms SplaySplit.actual_volume
