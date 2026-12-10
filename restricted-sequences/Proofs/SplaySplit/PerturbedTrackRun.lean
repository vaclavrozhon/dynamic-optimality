import SplaySplit.PerturbedTrackedRun

/-! Every actual perturbed forest admits the checked physical lineages.
Thus the coarse volume invoice is not restricted to hypothetical or
specially selected histories. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

theorem track_run {t F m a z R} (run : Run t F m a z R) :
    ∀ G : List TrackedComponent, (G.map TrackedComponent.erase).Perm F →
      (∀ c ∈ G, Date.Cold c.clock (t : Int) c.tree) → 0 < t →
      ∃ L first, TrackedRun t G m a z R L first := by
  classical
  induction run with
  | stop t F =>
    intro G _ _ _
    exact ⟨0,0,.stop t G⟩
  | split t x T l r h p F rest m a z R choose present path result next ih =>
    intro G perm cold positive
    have old : (T,h) ∈ G.map TrackedComponent.erase :=
      perm.mem_iff.2 (choose.mem_iff.2 List.mem_cons_self)
    obtain ⟨c,cm,erases⟩ := List.mem_map.1 old
    have tree : c.tree = T := congrArg Prod.fst erases
    have clock : c.clock = h := congrArg Prod.snd erases
    let remaining := G.erase c
    have selected : G.Perm (c :: remaining) := List.perm_cons_erase cm
    have remainder : (remaining.map TrackedComponent.erase).Perm rest := by
      have both := (selected.map TrackedComponent.erase).symm.trans (perm.trans choose)
      simpa only [List.map_cons,erases,List.perm_cons] using both
    have has : x ∈ c.tree := by simpa only [tree] using present
    have frames : p.frames = (descend c.tree x).2 := by simpa only [tree] using path
    have shape : p.finish c.tree x = .node x l r := by simpa only [tree] using result
    have fresh := cold c cm
    let left := c.cut false x t p l r positive fresh has frames shape
    let right := c.cut true x t p l r positive fresh has frames shape
    have children : ((left :: right :: remaining).map TrackedComponent.erase).Perm
        ((l,Date.paint h (t : Int) T x) :: (r,Date.paint h (t : Int) T x) :: rest) := by
      simpa only [left,right,List.map_cons,TrackedComponent.erase,TrackedComponent.cut_tree,
        TrackedComponent.cut_clock,Bool.false_eq_true,ite_false,ite_true,tree,clock] using
          (remainder.cons (r,Date.paint h (t : Int) T x)).cons (l,Date.paint h (t : Int) T x)
    have childCold : ∀ d ∈ left :: right :: remaining,
        Date.Cold d.clock ((t+1 : Nat) : Int) d.tree := by
      intro d member
      rcases List.mem_cons.1 member with atLeft | tail
      · subst d
        exact c.cut_cold false x t p l r positive fresh has frames shape
      rcases List.mem_cons.1 tail with atRight | other
      · subst d
        exact c.cut_cold true x t p l r positive fresh has frames shape
      · have original : d ∈ G := List.mem_of_mem_erase other
        intro y ym
        have before := cold d original y ym
        exact before.trans (by omega)
    obtain ⟨L,first,tracked⟩ := ih (left :: right :: remaining) children childCold (by omega)
    refine ⟨(c.lossHits x).card+L,(firstHits c.tree c.clock x).card+first,?_⟩
    have step := TrackedRun.split t x c p l r G remaining m a z R L first
      positive fresh has frames shape selected tracked
    simpa only [tree,clock] using step

/-- The native arbitrary-interleaving forest, without additional history
premises, satisfies the volume bound with its operational last-loss count. -/
theorem actual_volume (P : BinaryTree Nat) (bst : P.IsBST) {m a z R : Nat}
    (run : Run 1 [(P,Date.initial P)] m a z R) :
    ∃ L first, TrackedRun 1 [TrackedComponent.root P bst] m a z R L first ∧
      a+m ≤ 42*P.num_nodes + 8*L + R := by
  have erase : ([TrackedComponent.root P bst].map TrackedComponent.erase).Perm [(P,Date.initial P)] := by
    change [(P,Date.initial P)].Perm [(P,Date.initial P)]
    exact .refl _
  have cold : ∀ c ∈ [TrackedComponent.root P bst], Date.Cold c.clock (1 : Int) c.tree := by
    intro c member
    obtain rfl := List.mem_singleton.1 member
    exact Date.initial_fresh P
  obtain ⟨L,first,tracked⟩ := track_run run [TrackedComponent.root P bst] erase cold (by decide)
  exact ⟨L,first,tracked,tracked.volume P bst⟩

end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.track_run
#print axioms SplaySplit.Perturbed.actual_volume
