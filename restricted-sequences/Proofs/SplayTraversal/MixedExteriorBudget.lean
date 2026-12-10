import SplayTraversal.MixedLossFour
import SplayTraversal.MixedLedgerSum
import SplayTraversal.MixedEmptyWinners

/-! A row is charged only at its own child and at literal terminal visits.
The population fee is the union of actual touched names on the initial dictionary. -/
namespace SplayTraversal.Physical.Mixed
open SplayTree BinaryTree Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {t : BinaryTree Nat} {w : Fin n → Nat}

def exteriorVisits (C : Calendar t w) (i : Fin n) : Finset Nat :=
  (path t w i).toFinset.filter fun y => y < C.lo i ∨ C.hi i < y

theorem exterior_budget (C : Calendar t w) (bst : t.IsBST) (has : ∀i,w i∈t)
    (nonemptyChild : ∀i j d, C.child d i = some j →
      (winners t w i d (C.lo i) (C.hi i)).card ≤
        2*(exteriorLoss t w j (C.lo j) (C.hi j)).card+2) :
    (∑i,(exteriorVisits C i).card) ≤ 15*n+4*(names t w).card := by
  let L := fun i => (exteriorLoss t w i (C.lo i) (C.hi i)).card
  let W := fun (i : Fin n) d => winners t w i d (C.lo i) (C.hi i)
  let Z := terminal t w
  have lossRow (i : Fin n) : L i ≤ 4 + (Z i).card := by
    have later := four_later_losses C bst has i
    have parts := card_sdiff_add_card_inter (exteriorLoss t w i (C.lo i) (C.hi i)) (Z i)
    have bound := card_le_card (inter_subset_right (s₁:=exteriorLoss t w i (C.lo i) (C.hi i)) (s₂:=Z i))
    change _ ≤ _ + (Z i).card
    dsimp [L]
    dsimp only [Z] at *
    omega
  have lossTotal := sum_le_sum (s:=univ) (fun i _ => lossRow i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lossTotal
  have terminalTotal := terminal_sum t w
  change (∑i,(Z i).card) ≤ _ at terminalTotal
  have winnerPrice (i : Fin n) (d : Dir) : (W i d \ Z i).card ≤ sidePrice C L d i := by
    cases h : C.child d i with
    | none => simpa only [sidePrice,h,W,Z] using empty_winners bst has C i d h
    | some j =>
      exact (card_le_card sdiff_subset).trans (by simpa only [sidePrice,h,L] using nonemptyChild i j d h)
  have row (i : Fin n) : (exteriorVisits C i).card ≤
      L i + (sidePrice C L .L i + sidePrice C L .R i) + (Z i).card := by
    have cover : exteriorVisits C i ⊆
        ((exteriorLoss t w i (C.lo i) (C.hi i) ∪ (W i .L \ Z i)) ∪ (W i .R \ Z i)) ∪ Z i := by
      intro y ym
      obtain ⟨seen,ex⟩ := mem_filter.mp ym
      by_cases fin : y∈Z i
      · exact mem_union_right _ fin
      apply mem_union_left
      by_cases lost : y∈loss t w i
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨List.mem_toFinset.2 lost,ex⟩))
      rcases ex with low|high
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨seen,low,lost⟩,fin⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨seen,high,lost⟩,fin⟩)
    have cap := card_le_card cover
    have one := card_union_le (exteriorLoss t w i (C.lo i) (C.hi i)) (W i .L \ Z i)
    have two := card_union_le (exteriorLoss t w i (C.lo i) (C.hi i) ∪ (W i .L \ Z i)) (W i .R \ Z i)
    have three := card_union_le ((exteriorLoss t w i (C.lo i) (C.hi i) ∪ (W i .L \ Z i)) ∪ (W i .R \ Z i)) (Z i)
    have low := winnerPrice i .L
    have high := winnerPrice i .R
    change _ ≤ (exteriorLoss t w i (C.lo i) (C.hi i)).card + _ + _
    omega
  have combined := sum_le_sum (s:=univ) (fun i _ => row i)
  simp only [sum_add_distrib] at combined
  have kids := sidePrice_sum C L
  rw [sum_add_distrib] at kids
  omega

end
end SplayTraversal.Physical.Mixed
#print axioms SplayTraversal.Physical.Mixed.exterior_budget
