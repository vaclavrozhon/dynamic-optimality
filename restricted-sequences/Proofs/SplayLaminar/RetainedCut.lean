import SplayLaminar.RetainedMass

/-! A decomposition of the true unrestricted Splay charges, at coefficient
one on every lower piece. The top prefix and all lower ambient inputs
are interpreted in the same physical history. -/
namespace SplayLaminar.Preorder.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
open Execution
noncomputable section
variable (H:Execution)

def datesOf (U:Tree) := H.rowsOf (keys U)
def incidence (U:Tree) := H.contacts (forksOf U) (datesOf H U)
def hist (U:Tree) := H.historical (datesOf H U)
def volume (U:Tree) := H.rowCost (datesOf H U)

theorem rows_cut (f:Nat→Nat) {T U C:Tree} (bst:T.IsBST) (old:Top U T) (cut:Top C U) :
    (∑t∈datesOf H U,f t) = (∑t∈datesOf H C,f t) +
      ((blocks T U C).map (fun B=>∑t∈datesOf H B.2,f t)).sum := by
  rw [show (∑t∈datesOf H U,f t)=_ from actual_mass H f bst old,
      show (∑t∈datesOf H C,f t)=_ from actual_mass H f bst (cut.trans old), cut_mass (atKey H f) old cut]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro B mem
  obtain ⟨inside,lower,_,_⟩:=block_spec old cut bst mem
  exact (actual_mass H f (subtree_ordered inside bst) lower).symm

theorem size_cut {T U C:Tree} (bst:T.IsBST) (old:Top U T) (cut:Top C U) :
    (keys U).card=(keys C).card+((blocks T U C).map (fun B=>(keys B.2).card)).sum := by
  rw [size_mass bst old,size_mass bst (cut.trans old),cut_mass _ old cut]
  congr 1;apply congrArg List.sum;apply List.map_congr_left
  intro B mem
  obtain ⟨inside,lower,_,_⟩:=block_spec old cut bst mem
  exact (size_mass (subtree_ordered inside bst) lower).symm

theorem fork_cut {T U C:Tree} (whole:WholeSubtree T H.input) (old:Top U T) (cut:Top C U) :
    incidence H U = H.contacts (forksOf U) (datesOf H C) +
      ((blocks T U C).map (fun B=>incidence H B.2)).sum := by
  have bst:=subtree_ordered whole H.inputBST
  unfold incidence
  refine (rows_cut H _ bst old cut).trans ?_
  congr 1;apply congrArg List.sum;apply List.map_congr_left
  intro B mem
  obtain ⟨inside,lower,_,exactForks⟩:=block_spec old cut bst mem
  have marks:forksOf U⊆keys H.input:=fun _ h=>keys_mem.2 (whole.key_mem (old.retains (keys_mem.1 (forks_names _ h))))
  change H.contacts _ _ = _
  rw [←exactForks]
  apply restricted_colors H (trans_whole inside whole) marks
  intro j jm
  exact mem_filter.2 ⟨(mem_filter.1 jm).1,keys_mem.2 (lower.retains (keys_mem.1 (mem_filter.1 jm).2))⟩

theorem empty_palette (W:Finset Nat) : H.contacts ∅ W ≤ W.card := by
  calc
    _ ≤ ∑_i∈W,1 := by
      apply sum_le_sum
      intro i im
      apply (Finset.card_le_card (t:={0}) ?_).trans_eq (by simp)
      intro y ym
      obtain ⟨x,_,rfl⟩:=mem_image.1 ym
      simp [color,prior]
    _=W.card:=by simp

theorem dates_card (U:Tree) : (datesOf H U).card ≤ (keys U).card := by
  let W:=datesOf H U
  let src:Nat→Nat:=fun i=>(H.row i).key
  have inj:Set.InjOn src W:=by
    intro i im j jm eq
    exact H.row_injective (mem_range.1 (mem_filter.1 im).1) (mem_range.1 (mem_filter.1 jm).1) eq
  have sub:W.image src ⊆ keys U:=by
    intro x xm
    obtain ⟨i,im,rfl⟩:=mem_image.1 xm
    exact (mem_filter.1 im).2
  exact (card_image_of_injOn inj).symm.trans_le (card_le_card sub)

theorem path_price {T U C:Tree} (whole:WholeSubtree T H.input) (old:Top U T) (cut:Top C U)
    (path:forksOf C=∅) (e:Nat) (ep:1≤e) :
    e*H.contacts (forksOf U) (datesOf H C) ≤ colorScale e*(2*(keys C).card+(forksOf U).card+hist H C+1)+volume H C := by
  have raw:=upper_cut H whole (cut.trans old) (forksOf U) e ep
  dsimp only at raw
  rw [path] at raw
  have bound: H.contacts ∅ (H.rowsOf (keys C)) ≤ (keys C).card:=(empty_palette H _).trans (dates_card H _)
  apply raw.trans
  unfold hist volume datesOf
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  omega

#print axioms fork_cut
#print axioms path_price
end
end SplayLaminar.Preorder.Retained
