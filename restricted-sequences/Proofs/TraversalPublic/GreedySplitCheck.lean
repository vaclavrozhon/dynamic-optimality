import TraversalPublic.GreedySplitSpecification
import TraversalPublic.GreedySplit
import Geometry.GreedySplitRay

/-! Exact row-by-row bridge from the independently specified geometric
split process to the checked two-ray split execution. No tree
preprocessing, change of empty-rectangle ties, or clipping is used. -/
namespace TraversalReview
open BinaryTree SplayTree DequeGeometry DequeGeometry.GreedyStatic
namespace OrdinaryGreedySplit
noncomputable section
open Classical

private theorem closed_row (ks : List Int) (h : Int → Int) (x y : Int) :
    y ∈ Greedy.row ks h x ↔ Mark (fun z => z ∈ ks) h x y := by
  simp only [Greedy.row, List.mem_filter, Greedy.visible, List.all_eq_true,
    decide_eq_true_eq, Mark]
  constructor
  · rintro ⟨yes, vis⟩
    exact ⟨yes, fun z hz span ne => by
      have := vis z hz
      unfold Between at span
      omega⟩
  · rintro ⟨yes, vis⟩
    refine ⟨yes, fun z hz => ?_⟩
    by_cases same : z = y
    · exact .inl same
    by_cases span : Between x y z
    · exact .inr (.inr (.inr (vis z hz span same)))
    · unfold Between at span
      omega

private theorem paint_mark (s : Int) (ks : List Int) (h : Int → Int) (x : Int) :
    paint s ks h x = fun y => if Mark (fun z => z ∈ ks) h x y then s else h y := by
  funext y
  simp only [paint, List.contains_iff_mem, closed_row]

private theorem row_scans (s : Int) (L R : List Int) (h : Int → Int) (x : Int)
    (ordered : (L ++ x :: R).Pairwise (· < ·)) :
    L.map (paint s (L ++ x :: R) h x) = GreedySplit.leftRay s (h x) (L.map h) ∧
    R.map (paint s (L ++ x :: R) h x) = GreedySplit.rightRay s (h x) (R.map h) := by
  obtain ⟨left, right⟩ := DequeGeometry.GreedySplit.both_scans h s L x R ordered
  rw [paint_mark]
  refine ⟨?_, right⟩
  simpa only [GreedySplit.leftRay, List.reverse_reverse] using congrArg List.reverse left

private theorem paint_count (s : Int) (ks : List Int) (h : Int → Int) (x : Int)
    (part : List Int) (within : part ⊆ ks) (cold : ∀ y ∈ ks, h y < s) :
    (part.map (paint s ks h x)).count s =
      (part.filter (Greedy.visible ks h x)).length := by
  induction part with
  | nil => simp
  | cons y tail ih =>
    have here := within (.head _)
    have back : tail ⊆ ks := fun _ member => within (.tail _ member)
    have old := cold y here
    have condition : (Greedy.row ks h x).contains y = true ↔
        Greedy.visible ks h x y = true := by
      simp only [List.contains_iff_mem, Greedy.row, List.mem_filter, here, true_and]
    by_cases yes : Greedy.visible ks h x y = true
    · simp only [List.map_cons, List.count_cons, paint, condition.mpr yes, ite_true,
        beq_self_eq_true, List.filter_cons, yes, List.length_cons]
      rw [ih back]
    · have no : (Greedy.row ks h x).contains y ≠ true := fun hit => yes (condition.mp hit)
      have ne : h y ≠ s := ne_of_lt old
      simp only [List.map_cons, List.count_cons, paint, ite_eq_right no,
        show (h y == s) = false from beq_eq_false_iff_ne.mpr ne,
        List.filter_cons, Bool.eq_false_iff.mpr yes]
      exact ih back

private theorem row_cost (s : Int) (L R : List Int) (h : Int → Int) (x : Int)
    (ordered : (L ++ x :: R).Pairwise (· < ·))
    (cold : ∀ y ∈ L ++ x :: R, h y < s) :
    (Greedy.row (L ++ x :: R) h x).length =
      1 + (GreedySplit.leftRay s (h x) (L.map h)).count s +
        (GreedySplit.rightRay s (h x) (R.map h)).count s := by
  have rows := row_scans s L R h x ordered
  have left := paint_count s (L ++ x :: R) h x L
    (fun _ member => List.mem_append_left _ member) cold
  have right := paint_count s (L ++ x :: R) h x R
    (fun _ member => List.mem_append_right _ (.tail _ member)) cold
  rw [rows.1] at left
  rw [rows.2] at right
  have source : Greedy.visible (L ++ x :: R) h x x = true := by
    simp only [Greedy.visible, List.all_eq_true, decide_eq_true_eq, min_self, max_self]
    intro z _
    omega
  simp only [Greedy.row, List.filter_append, List.filter_cons, source, ↓reduceIte,
    List.length_append, List.length_cons]
  omega

private def projection (part : Component) : List Int := part.keys.map part.profile

private theorem project_run {s : Int} {forest : List Component} {word : List Int} {cost : Nat}
    (run : Run s forest word cost) :
    (∀ a ∈ forest, a.keys.Pairwise (· < ·)) →
    (∀ a ∈ forest, ∀ y ∈ a.keys, a.profile y < s) →
      GreedySplit.Run s (forest.map projection) word.length cost := by
  induction run with
  | stop s forest => exact fun _ _ => .stop _ _
  | @split s forest rest L R h x word cost choose next ih =>
    intro ordered cold
    have selected : (⟨L ++ x :: R, h⟩ : Component) ∈ forest :=
      choose.mem_iff.2 (.head _)
    have bst := ordered _ selected
    have cool := cold _ selected
    have parts := List.pairwise_append.1 bst
    have newCold : ∀ K : List Int, K ⊆ L ++ x :: R →
        ∀ y ∈ K, paint s (L ++ x :: R) h x y < s + 1 := by
      intro K within y member
      have old : h y < s := cool y (within member)
      unfold paint
      split <;> omega
    have tailOrdered : ∀ a ∈
        (⟨L, paint s (L ++ x :: R) h x⟩ : Component) ::
          ⟨R, paint s (L ++ x :: R) h x⟩ :: rest, a.keys.Pairwise (· < ·) := by
      intro a member
      rcases List.mem_cons.1 member with rfl | more
      · exact parts.1
      rcases List.mem_cons.1 more with rfl | unchanged
      · exact (List.pairwise_cons.1 parts.2.1).2
      · exact ordered _ (choose.mem_iff.2 (.tail _ unchanged))
    have tailCold : ∀ a ∈
        (⟨L, paint s (L ++ x :: R) h x⟩ : Component) ::
          ⟨R, paint s (L ++ x :: R) h x⟩ :: rest,
          ∀ y ∈ a.keys, a.profile y < s + 1 := by
      intro a member y present
      rcases List.mem_cons.1 member with rfl | more
      · exact newCold L (fun _ m => List.mem_append_left _ m) y present
      rcases List.mem_cons.1 more with rfl | unchanged
      · exact newCold R (fun _ m => List.mem_append_right _ (.tail _ m)) y present
      · have := cold _ (choose.mem_iff.2 (.tail _ unchanged)) y present
        omega
    have tail := ih tailOrdered tailCold
    have rays := row_scans s L R h x bst
    simp only [List.map_cons, projection] at tail
    rw [rays.1, rays.2] at tail
    have selectedProjection : (forest.map projection).Perm
        ((L.map h ++ h x :: R.map h) :: rest.map projection) := by
      simpa only [projection, List.map_append, List.map_cons] using choose.map projection
    have literal := GreedySplit.Run.split s (h x) (L.map h) (R.map h)
      (forest.map projection) (rest.map projection) word.length cost selectedProjection tail
    rw [← row_cost s L R h x bst cool] at literal
    simpa only [List.length_cons] using literal

end
end OrdinaryGreedySplit

 theorem greedy_split : GreedySplitBound := by
  obtain ⟨C, bound⟩ := GreedySplit.arbitrary_interleaving
  refine ⟨max C 1, by omega, ?_⟩
  intro P bst word cost run
  have ordered : ∀ a ∈ [OrdinaryGreedySplit.initial P], a.keys.Pairwise (· < ·) := by
    intro a member
    obtain rfl := List.mem_singleton.1 member
    exact (IsBST_iff_toKeyList_sorted P).1 bst
  have cold : ∀ a ∈ [OrdinaryGreedySplit.initial P], ∀ y ∈ a.keys,
      a.profile y < (Greedy.height P : Int) + 1 := by
    intro a member y _
    obtain rfl := List.mem_singleton.1 member
    simp only [OrdinaryGreedySplit.initial]
    omega
  have physical := OrdinaryGreedySplit.project_run run ordered cold
  have paid := bound ((Greedy.height P : Int) + 1)
    (P.toKeyList.map (fun y => (Greedy.height P : Int) - Greedy.depth P y))
    word.length cost (by
      intro v member
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 member
      omega) physical
  refine ⟨paid.1, ?_⟩
  have length : (P.toKeyList.map (fun y => (Greedy.height P : Int) - Greedy.depth P y)).length =
      P.num_nodes := by simp [num_nodes_eq_length_toKeyList]
  rw [length] at paid
  exact paid.2.trans (Nat.mul_le_mul_right P.num_nodes (Nat.le_max_left C 1))

end TraversalReview
#print axioms TraversalReview.greedy_split
