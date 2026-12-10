import SplaySplit.PerturbedDatedBranch

/-! First visits consume one global stock, including across both real
daughters. The stock is the live keys with nonpositive initial timestamps. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def unseen (T : BinaryTree Nat) (h : Date.Height) : Finset Nat :=
  T.toKeyList.toFinset.filter (fun y => h y ≤ 0)

theorem unseen_after (T : BinaryTree Nat) (h : Date.Height) (x date : Nat)
    (p : Packing Nat) (path : p.frames = (descend T x).2) (positive : 0 < date) :
    unseen (p.finish T x) (Date.paint h (date : Int) T x) = unseen T h \ (visited T x).toFinset := by
  ext y
  simp only [unseen, mem_filter, List.mem_toFinset, p.finish_keys path, mem_sdiff, Date.paint]
  by_cases seen : y ∈ visited T x
  · simp [seen, Nat.ne_of_gt positive]
  · simp [seen]

theorem firstHits_eq (T : BinaryTree Nat) (h : Date.Height) (x : Nat) :
    firstHits T h x = unseen T h ∩ (visited T x).toFinset := by
  ext y
  simp only [firstHits, unseen, mem_filter, mem_inter, List.mem_toFinset]
  constructor
  · intro ⟨seen, first⟩
    exact ⟨⟨mem_iff_mem_toKeyList.1 (visited_mem seen), first⟩, seen⟩
  · exact fun ⟨⟨_, first⟩, seen⟩ => ⟨seen, first⟩

/-- The exact initial stock cannot be recharged separately in each daughter. -/
theorem first_split_stock {T l r : BinaryTree Nat} {h : Date.Height} {x date : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (has : x ∈ T) (positive : 0 < date)
    (shape : p.finish T x = .node x l r) :
    (firstHits T h x).card + (unseen l (Date.paint h (date : Int) T x)).card +
      (unseen r (Date.paint h (date : Int) T x)).card = (unseen T h).card := by
  let h' := Date.paint h (date : Int) T x
  have rootSeen : x ∈ visited T x := by
    rw [visited_native bst has]
    simp
  have rootClock : h' x = (date : Int) := by simp [h', Date.paint, rootSeen]
  have pos : (0 : Int) < (date : Int) := by exact_mod_cast positive
  have ordered : (.node x l r : BinaryTree Nat).IsBST := shape ▸ p.finish_bst path bst
  have union : unseen (.node x l r) h' = unseen l h' ∪ unseen r h' := by
    ext y
    simp only [unseen, mem_filter, List.mem_toFinset, toKeyList, List.mem_append,
      List.mem_singleton, mem_union, or_assoc]
    constructor
    · intro ⟨member, first⟩
      rcases member with left | equal | right
      · exact .inl ⟨left, first⟩
      · subst y
        rw [rootClock] at first
        exact (pos.not_ge first).elim
      · exact .inr ⟨right, first⟩
    · rintro (⟨left, first⟩ | ⟨right, first⟩)
      · exact ⟨.inl left, first⟩
      · exact ⟨.inr (.inr right), first⟩
  have dis : Disjoint (unseen l h') (unseen r h') := by
    apply disjoint_left.2
    intro y left right
    have small := lt_of_IsBST_left _ _ _ ordered
      (mem_iff_mem_toKeyList.2 (List.mem_toFinset.1 (mem_filter.1 left).1))
    have large := gt_of_IsBST_right _ _ _ ordered
      (mem_iff_mem_toKeyList.2 (List.mem_toFinset.1 (mem_filter.1 right).1))
    omega
  have after := unseen_after T h x date p path positive
  change unseen (p.finish T x) h' = _ at after
  have count := card_sdiff_add_card_inter (unseen T h) (visited T x).toFinset
  rw [←firstHits_eq, ←after, shape, union, card_union_of_disjoint dis] at count
  change _ + (unseen l h').card + (unseen r h').card = _
  omega

theorem unseen_size (T : BinaryTree Nat) (h : Date.Height) :
    (unseen T h).card ≤ T.num_nodes :=
  (card_le_card (filter_subset _ _)).trans
    ((List.toFinset_card_le _).trans_eq (num_nodes_eq_length_toKeyList T).symm)

end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.first_split_stock
