import TraversalPublic.SparseSplaySpecification
import SplayLaminar.SparseLossPublic

namespace TraversalReview
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Sparse

private theorem sparse_preorder_agrees {α : Type} (Q : BinaryTree α) :
    preorder Q = SplayPath.preorder Q := by
  induction Q with
  | nil => rfl
  | node key left right il ir => simp [preorder, SplayPath.preorder, il, ir]

variable {α : Type} [LinearOrder α]

private theorem footprint_member (P : BinaryTree α) (w : List α) (y : α) :
    y∈footprint P w ↔ ∃ x∈w, y∈visited P x := by
  simp [footprint]

private theorem in_dictionary {P : BinaryTree α} {w : List α} {y : α}
    (h : y∈footprint P w) : y∈P := by
  obtain ⟨_,_,h⟩ := (footprint_member ..).1 h
  exact visited_mem h

private theorem footprint_branch (l r : BinaryTree α) (k a : α) (as : List α) :
    footprint (.node k l r) (a::as) = insert k
      (footprint l ((a::as).filter (fun x=>x<k)) ∪ footprint r ((a::as).filter (fun x=>k<x))) := by
  ext y
  simp only [footprint_member, Finset.mem_insert, Finset.mem_union, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x,xin,hit⟩
    rcases lt_trichotomy x k with low|rfl|high
    · simp [visited,low,low.ne] at hit
      exact hit.elim Or.inl (fun h=>Or.inr (Or.inl ⟨x,⟨xin,low⟩,h⟩))
    · have eq : y=x := by simpa [visited] using hit
      exact Or.inl eq
    · simp [visited,high.ne',not_lt.mpr high.le] at hit
      exact hit.elim Or.inl (fun h=>Or.inr (Or.inr ⟨x,⟨xin,high⟩,h⟩))
  · rintro (rfl|⟨x,⟨xin,low⟩,hit⟩|⟨x,⟨xin,high⟩,hit⟩)
    · refine ⟨a,List.mem_cons_self,?_⟩
      by_cases eq : a=y <;> simp [visited,eq]
    · exact ⟨x,xin,by simp [visited,low,low.ne,hit]⟩
    · exact ⟨x,xin,by simp [visited,high.ne',not_lt.mpr high.le,hit]⟩

theorem pruned_size_agrees (P : BinaryTree α) (bst : P.IsBST) (w : List α) :
    prunedSize P w = (footprint P w).card := by
  induction P generalizing w with
  | nil =>
    have none : footprint .nil w = ∅ := by
      ext y
      simp [footprint_member,visited]
    simp [prunedSize,none]
  | node k l r il ir =>
    cases w with
    | nil => simp [prunedSize,footprint]
    | cons a as =>
      rw [footprint_branch]
      have left (y) (m : y∈footprint l ((a::as).filter fun x=>decide (x<k))) : y<k :=
        lt_of_IsBST_left _ _ _ bst (in_dictionary m)
      have right (y) (m : y∈footprint r ((a::as).filter fun x=>decide (k<x))) : k<y :=
        gt_of_IsBST_right _ _ _ bst (in_dictionary m)
      have dis : Disjoint (footprint l ((a::as).filter fun x=>decide (x<k)))
          (footprint r ((a::as).filter fun x=>decide (k<x))) :=
        Finset.disjoint_left.2 fun y m n=>lt_asymm (left y m) (right y n)
      have absent : k∉footprint l ((a::as).filter fun x=>decide (x<k)) ∪
          footprint r ((a::as).filter fun x=>decide (k<x)) := by
        intro h
        exact (Finset.mem_union.1 h).elim (fun m=>lt_irrefl _ (left _ m)) (fun m=>lt_irrefl _ (right _ m))
      rw [Finset.card_insert_of_notMem absent,Finset.card_union_of_disjoint dis]
      simp only [prunedSize,List.isEmpty_cons,Bool.false_eq_true,ite_false,
        il (IsBST_left_of_IsBST bst),ir (IsBST_right_of_IsBST bst)]
      omega

theorem sparse_splay_traversal : SparseSplayTraversalBound := by
  obtain ⟨C,bill⟩:=ordinary_partial_preorder_tight
  refine ⟨C+1,by omega,?_⟩
  intro α inst P Q bst valid contained
  change (prunedSize P (preorder Q) : ℝ) ≤ splay.sequence_cost P (preorder Q).get+(preorder Q).length ∧
    splay.sequence_cost P (preorder Q).get+(preorder Q).length ≤ ((C+1 : Nat) : ℝ)*prunedSize P (preorder Q)
  rw [sparse_preorder_agrees,pruned_size_agrees P bst]
  obtain ⟨lower,upper,exactCost⟩:=bill P Q bst valid contained
  rw [exactCost]
  refine ⟨by exact_mod_cast lower,?_⟩
  have upper' := upper.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
  exact_mod_cast upper'

end TraversalReview
#print axioms TraversalReview.sparse_splay_traversal
