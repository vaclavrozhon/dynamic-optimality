import SplaySplit.BranchTrace
import SplayTraversal.ComponentFringe

/-! The marked-single row invoice in a destructive split component.
All earlier split pivots separate the whole current component. Thus
every native opposite mate is live and no historical-mate fee is needed.
This is a local statement about literal current BST paths. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A genuine subtree covering certificate issued from an exterior,
already split key. Only its restriction to the current component matters. -/
def CutMarked (T : Tree) (lo hi y : Nat) : Prop :=
  ∃ u, (u < lo ∨ hi < u) ∧ SeparatedFrom T u ∧ Nonempty (Covered T y u)

theorem one_cut_opposite {T : Tree} {x lo hi : Nat} (bst : T.IsBST)
    (out : x < lo ∨ hi < x) (E : Finset Nat)
    (inc : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi)
    (marked : ∀ y ∈ E, CutMarked T lo hi y)
    (seen : ∀ y ∈ E, y ∈ visited T x)
    (paired : ∀ y ∈ E, ∃ q, between q y x ∧ q ∈ visited T x ∧
      Adjacent y q (visited T x)) : E.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  suffices no : ∀ a ∈ E, ∀ b ∈ E, a < b → False by
    intro a ma b mb
    exact le_antisymm (le_of_not_gt (no b mb a ma)) (le_of_not_gt (no a ma b mb))
  intro a ma b mb ab
  have ra := inc a ma
  have rb := inc b mb
  rcases out with low | high
  · obtain ⟨u, dir, side, ⟨cert⟩⟩ := marked a ma
    rcases dir with lower | upper
    · obtain ⟨q, opp, hit, adj⟩ := paired b mb
      have uq : u < q := by
        rcases side with below | above
        · have impossible := below _ (visited_mem (seen a ma))
          omega
        · exact above _ (visited_mem hit)
      have qx : q < x := by unfold between at opp; omega
      have sub := cert.covers q (visited_mem hit) (.inr ⟨uq, by omega⟩)
      have dp := depth_in_subtree bst cert.whole sub (by omega)
      have ds := depth_above bst (show x < a from by omega) ab (seen a ma) (seen b mb)
      have gap := adjacent_gap bst adj
      omega
    · exact away_left bst cert (by omega) ab (by omega) (seen a ma) (seen b mb)
  · obtain ⟨u, dir, side, ⟨cert⟩⟩ := marked b mb
    rcases dir with lower | upper
    · exact away_right bst cert (by omega) ab (by omega) (seen a ma) (seen b mb)
    · obtain ⟨q, opp, hit, adj⟩ := paired a ma
      have qu : q < u := by
        rcases side with below | above
        · exact below _ (visited_mem hit)
        · have impossible := above _ (visited_mem (seen b mb))
          omega
      have qx : x < q := by unfold between at opp; omega
      have sub := cert.covers q (visited_mem hit) (.inl ⟨by omega, qu⟩)
      have dp := depth_in_subtree bst cert.whole sub (by omega)
      have ds := depth_below bst ab (show b < x from by omega) (seen a ma) (seen b mb)
      have gap := adjacent_gap bst adj
      omega

/-- At most three already marked clipped singles occur on a true
exterior row in a destructive split component. There is no receipt term. -/
theorem cut_marked_singles {T : Tree} {x lo hi : Nat} (bst : T.IsBST) (has : x ∈ T)
    (out : x < lo ∨ hi < x) (E : Finset Nat)
    (seen : ∀ y ∈ E, y ∈ hitsIn lo hi T x)
    (marked : ∀ y ∈ E, CutMarked T lo hi y)
    (single : ∀ y ∈ E, (y, .single) ∈ frameTape lo hi (descend T x).2) : E.card ≤ 3 := by
  let xs := hitsIn lo hi T x
  let U := E.filter (fun y => ¬Extreme y xs)
  have us : U ⊆ E := filter_subset _ _
  have physical := visited_native bst has
  have inc (y : Nat) (ey : y ∈ E) : lo ≤ y ∧ y ≤ hi := by
    simpa [inRange] using (List.mem_filter.mp (seen y ey)).2
  have inner (y : Nat) (uy : y ∈ U) : ∃ q, between q y x ∧ q ∈ visited T x ∧
      Adjacent y q (visited T x) := by
    obtain ⟨ey, notEnd⟩ := mem_filter.mp uy
    rcases singleton_mates _ (single y ey) with top | ⟨q, beyond, mat⟩
    · apply False.elim (notEnd (top_extreme bst out (inc y ey) _))
      rw [physical]
      exact top_append top _
    · have raw := mates_adj mat
      have qn := frame_not_source bst (native_adj_hits raw).2
      have adj : Adjacent y q (visited T x) := by
        rw [physical]
        exact adjacent_append raw _
      have opposite : between q y x := by
        by_contra outside
        exact notEnd (mixed_edge_extreme bst out (inc y ey) beyond
          (by unfold between at *; tauto) qn adj)
      exact ⟨q, opposite, (native_adj_hits adj).2, adj⟩
  have one := one_cut_opposite bst out U (fun y u => inc y (us u))
    (fun y u => marked y (us u)) (fun y u => (List.mem_filter.mp (seen y (us u))).1) inner
  let Z := E.filter (fun y => Extreme y xs)
  have two := extreme_count Z xs (fun y h => seen y (mem_filter.mp h).1)
    (fun y h => (mem_filter.mp h).2)
  have partition := card_filter_add_card_filter_not (s := E) (p := fun y => Extreme y xs)
  change Z.card + U.card = E.card at partition
  omega

end
end SplaySplit
#print axioms SplaySplit.one_cut_opposite
#print axioms SplaySplit.cut_marked_singles
