import SplayLaminar.SparseLossDefs
import SplayLaminar.SparseLossWall
import SplayLaminar.SparseInventory
import SplayLaminar.HistoryCertified
import SplayLaminar.RetireGroups

/-! A genuine ordinary traversal costs at most a constant times its number
of fresh recontacts whose unique immediately preceding frame lost, plus n. -/
namespace SplayLaminar.Preorder.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H:PartialExecution)

def neverBefore (j:Fin H.dates):Finset Nat:=H.support.filter
  (fun y=> y∈(H.truePath j) ∧ ∀k:Fin H.dates,k<j→y∉(H.truePath k))

def oldVisits (j:Fin H.dates):Finset Nat:=(H.truePath j).toFinset \ H.names j

theorem historical_card (j:Fin H.dates) : (H.oldVisits j).card =
    (outsideKeys H.initial H.word j).length := by
  have sub : H.names j ⊆ (H.truePath j).toFinset := fun y h=>
    List.mem_toFinset.2 (H.skeleton.componentHits_mem.1 (List.mem_toFinset.1 h)).1
  have full : (H.truePath j).toFinset.card = (H.truePath j).length :=
    List.toFinset_card_of_nodup (visited_nodup _ (seq_bst H.initialBST _ _))
  have split := H.partition_row j
  change (H.truePath j).length=_ at split
  rw [oldVisits,card_sdiff_of_subset sub,full,split,Nat.add_sub_cancel_left]

theorem virgin_total : (∑j:Fin H.dates,(H.neverBefore j).card) ≤ H.support.card :=by
  have dis:∀i∈(univ:Finset (Fin H.dates)),∀j∈univ,i≠j→Disjoint (H.neverBefore i) (H.neverBefore j):=by
    intro i _ j _ ne
    apply disjoint_left.2
    intro y yi yj
    obtain ⟨_,seen,none⟩:=mem_filter.1 yi
    obtain ⟨_,touch,never⟩:=mem_filter.1 yj
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact never i lt seen
    · exact none j gt touch
  have sub:univ.biUnion H.neverBefore⊆H.support:=by
    intro y ym
    obtain ⟨i,_,h⟩:=mem_biUnion.1 ym
    exact (mem_filter.1 h).1
  exact (card_biUnion dis).ge.trans (card_le_card sub)

theorem preceding {j:Fin H.dates} {y:Nat} (seen:y∈(H.truePath j))
    (prior:∃i:Fin H.dates,i<j ∧ y∈(H.truePath i)) :
    ∃i:Fin H.dates,H.Recontact i j y:=by
  let dates:=univ.filter (fun i:Fin H.dates=>i<j ∧ y∈(H.truePath i))
  have ne:dates.Nonempty:=by
    obtain ⟨i,h⟩:=prior
    exact ⟨i,mem_filter.2 ⟨mem_univ _,h⟩⟩
  let b:=dates.max' ne
  have h:=(mem_filter.1 (show b∈dates from max'_mem _ _)).2
  refine ⟨b,h.1,h.2,seen,?_⟩
  intro i bi ij hit
  exact bi.not_ge (le_max' _ _ (mem_filter.2 ⟨mem_univ _,ij,hit⟩))

theorem clock_mark_seen {j:Fin H.dates} {y:Nat} (hit:y∈H.strictMarks j) : y∈(H.truePath j):=by
  let T:=splaySeq H.initial H.word
  let h:=Transfer.heights H.initial H.word
  have member := H.present
  have inv (s:Fin (H.dates+1)):Date.Valid (h s) (T s) ∧ Date.Cold (h s) ((s.val+1:Nat):Int) (T s):=by
    induction s using Fin.induction with
    | zero=>exact ⟨Date.initial_valid H.initialBST,Date.initial_fresh _⟩
    | succ i ih=>
      dsimp only [h,T]
      simp only [Transfer.heights_succ,splaySeq_succ,Fin.val_succ]
      exact ⟨Date.row_valid (seq_bst H.initialBST _ _) (seq_member (member i) _ _) ih.2 ih.1,Date.next_fresh _ ih.2⟩
  apply Date.strict_seen (seq_bst H.initialBST H.word j.castSucc) _ (seq_member (member j) _ _) (mem_filter.1 hit).2
  exact Date.valid_heap (inv j.castSucc).1

theorem loss_row (j:Fin H.dates) :
    (H.strictMarks j).card ≤ (H.neverBefore j).card+(H.oldVisits j).card+4+(H.lossReceipts j).card:=by
  have filt:H.strictMarks j ⊆ ((H.neverBefore j∪H.oldVisits j)∪H.winMarks j)∪H.lossReceipts j:=by
    intro y m
    have seen:=H.clock_mark_seen m
    by_cases active:InComponent H.word j y
    · by_cases previous:∃i:Fin H.dates,i<j ∧ y∈H.truePath i
      · obtain ⟨i,next⟩:=H.preceding seen previous
        by_cases lost:H.Lost i y
        · have fresh:y∈H.names j:=List.mem_toFinset.2 (H.skeleton.componentHits_mem.2 ⟨seen,active⟩)
          exact mem_union_right _ (mem_filter.2 ⟨fresh,i,next,lost⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨m,active,i,next,lost⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2
          ⟨H.seen_in_support j seen,seen,fun i ij hit=>previous ⟨i,ij,hit⟩⟩)))
    · have no:y∉H.names j:=fun h=>active (H.skeleton.componentHits_mem.1 (List.mem_toFinset.1 h)).2
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨List.mem_toFinset.2 seen,no⟩)))
  have old:=card_union_le (H.neverBefore j) (H.oldVisits j)
  have win:=card_union_le (H.neverBefore j∪H.oldVisits j) (H.winMarks j)
  have both:=card_union_le ((H.neverBefore j∪H.oldVisits j)∪H.winMarks j) (H.lossReceipts j)
  have full:=card_le_card filt
  have small:=H.four_winner_marks j
  omega

theorem cost_of_loss_receipts :
    H.visits ≤ 16*H.support.card+33*H.dates+4*∑j:Fin H.dates,(H.lossReceipts j).card :=by
  have whole:=Transfer.strict_visit_budget H.initial H.word H.initialBST H.present
  have total:=sum_le_sum (s:=univ) (fun j _=>H.loss_row j)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  simp_rw [H.historical_card] at total
  change H.visits ≤ 4*(∑j:Fin H.dates,(H.strictMarks j).card)+H.dates at whole
  have virgin:=H.virgin_total
  have outside:=H.outside_budget
  omega

end
end SplayLaminar.Preorder.PartialExecution
#print axioms SplayLaminar.Preorder.PartialExecution.cost_of_loss_receipts
