import SplayLaminar.MixedLossWallBudget
import SplayLaminar.MixedHistory

/-! The path-length cost of an ordinary Splay execution on a locally oriented
depth-first order is controlled by old frames and actual fresh loss receipts. -/
namespace SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H:SplayLaminar.Mixed.Execution)

def allNames := H.input.toKeyList.toFinset

private theorem all_names_size : H.allNames.card ≤ H.dates := by
  have sub : H.allNames ⊆ (univ : Finset (Fin H.dates)).image H.word := by
    intro x xm
    obtain ⟨t,tm,key⟩ := H.query_date (mem_iff_mem_toKeyList.2 (List.mem_toFinset.1 xm))
    exact mem_image.2 ⟨⟨t,tm⟩,mem_univ _,key⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

def neverBefore (j:Fin H.dates):Finset Nat:=H.allNames.filter
  (fun y=> y∈(H.atDate j.val).hits ∧ ∀k:Fin H.dates,k<j→y∉(H.atDate k.val).hits)

def oldVisits (j:Fin H.dates):Finset Nat:=(H.atDate j.val).hits.toFinset \ H.freshNames j

theorem historical_card (j:Fin H.dates) : (H.oldVisits j).card =
    ((H.frames j.val).filter (fun y=>decide (H.old j.val y))).length := by
  have sub:H.freshNames j⊆(H.atDate j.val).hits.toFinset:=fun y h=>List.mem_toFinset.2 ((H.mem_fresh j.isLt).1 h).1
  have full: (H.atDate j.val).hits.toFinset.card=(H.atDate j.val).hits.length:=
    List.toFinset_card_of_nodup (hits_nodup _ (H.native_bst j.isLt) _)
  have split:=H.exact_row_cost j.isLt
  rw [oldVisits,card_sdiff_of_subset sub,full,split,Nat.add_sub_cancel_left]

theorem virgin_total : (∑j:Fin H.dates,(H.neverBefore j).card) ≤ H.dates :=by
  have dis:∀i∈(univ:Finset (Fin H.dates)),∀j∈univ,i≠j→Disjoint (H.neverBefore i) (H.neverBefore j):=by
    intro i _ j _ ne
    apply disjoint_left.2
    intro y yi yj
    obtain ⟨_,seen,none⟩:=mem_filter.1 yi
    obtain ⟨_,touch,never⟩:=mem_filter.1 yj
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact never i lt seen
    · exact none j gt touch
  have sub:univ.biUnion H.neverBefore⊆H.allNames:=by
    intro y ym
    obtain ⟨i,_,h⟩:=mem_biUnion.1 ym
    exact (mem_filter.1 h).1
  exact (card_biUnion dis).ge.trans ((card_le_card sub).trans H.all_names_size)

theorem preceding {j:Fin H.dates} {y:Nat} (seen:y∈(H.atDate j.val).hits)
    (prior:∃i:Fin H.dates,i<j ∧ y∈(H.atDate i.val).hits) :
    ∃i:Fin H.dates,H.Recontact i j y:=by
  let dates:=univ.filter (fun i:Fin H.dates=>i<j ∧ y∈(H.atDate i.val).hits)
  have ne:dates.Nonempty:=by
    obtain ⟨i,h⟩:=prior
    exact ⟨i,mem_filter.2 ⟨mem_univ _,h⟩⟩
  let b:=dates.max' ne
  have h:=(mem_filter.1 (show b∈dates from max'_mem _ _)).2
  refine ⟨b,h.1,h.2,seen,?_⟩
  intro i bi ij hit
  exact bi.not_ge (le_max' _ _ (mem_filter.2 ⟨mem_univ _,ij,hit⟩))

theorem clock_mark_seen {j:Fin H.dates} {y:Nat} (hit:y∈H.strictMarks j) : y∈(H.atDate j.val).hits:=by
  let T:=splaySeq H.initial H.word
  let h:=Transfer.heights H.initial H.word
  have member (i:Fin H.dates):H.word i∈H.initial:=(H.same _).2 (request_in (H.row_mem i.isLt))
  have inv (s:Fin (H.dates+1)):Date.Valid (h s) (T s) ∧ Date.Cold (h s) ((s.val+1:Nat):Int) (T s):=by
    induction s using Fin.induction with
    | zero=>exact ⟨Date.initial_valid H.initialBST,Date.initial_fresh _⟩
    | succ i ih=>
      dsimp only [h,T]
      simp only [Transfer.heights_succ,splaySeq_succ,Fin.val_succ]
      exact ⟨Date.row_valid (seq_bst H.initialBST _ _) (seq_member (member i) _ _) ih.2 ih.1,Date.next_fresh _ ih.2⟩
  apply Date.strict_seen (H.native_bst j.isLt) _ (H.native_has j.isLt) (mem_filter.1 hit).2
  rw [H.state_agrees j]
  exact Date.valid_heap (inv j.castSucc).1

theorem loss_row (j:Fin H.dates) :
    (H.strictMarks j).card ≤ (H.neverBefore j).card+(H.oldVisits j).card+4+(H.lossReceipts j).card:=by
  have filt:H.strictMarks j ⊆ ((H.neverBefore j∪H.oldVisits j)∪H.winMarks j)∪H.lossReceipts j:=by
    intro y m
    have seen:=H.clock_mark_seen m
    by_cases older:H.old j.val y
    · have no:y∉H.freshNames j:=fun h=>(H.fresh_iff j.isLt seen).2 ((H.mem_fresh j.isLt).1 h).2 older
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨List.mem_toFinset.2 seen,no⟩)))
    · by_cases visited:∃i:Fin H.dates,i<j ∧ y∈(H.atDate i.val).hits
      · obtain ⟨i,next⟩:=H.preceding seen visited
        by_cases lost:H.Lost i y
        · have fresh:= (H.mem_fresh j.isLt).2 ⟨seen,(H.fresh_iff j.isLt seen).1 older⟩
          exact mem_union_right _ (mem_filter.2 ⟨fresh,i,next,lost⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨m,older,i,next,lost⟩))
      · have init:y∈H.allNames:=List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (H.on_input j.isLt seen))
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2
          ⟨init,seen,fun i ij hit=>visited ⟨i,ij,hit⟩⟩)))
  have old:=card_union_le (H.neverBefore j) (H.oldVisits j)
  have win:=card_union_le (H.neverBefore j∪H.oldVisits j) (H.winMarks j)
  have both:=card_union_le ((H.neverBefore j∪H.oldVisits j)∪H.winMarks j) (H.lossReceipts j)
  have full:=card_le_card filt
  have small:=H.four_winner_marks j
  omega

theorem cost_of_history_and_loss_receipts :
    H.rowCost H.allRows ≤ 21*H.dates+4*H.historical H.allRows+4*∑j:Fin H.dates,(H.lossReceipts j).card :=by
  have member (i:Fin H.dates):H.word i∈H.initial:=(H.same _).2 (request_in (H.row_mem i.isLt))
  have whole:=Transfer.strict_visit_budget H.initial H.word H.initialBST member
  have total:=sum_le_sum (s:=univ) (fun j _=>H.loss_row j)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  have hist:(∑i:Fin H.dates,(H.oldVisits i).card)=H.historical H.allRows:=by
    simp_rw [H.historical_card]
    exact Fin.sum_univ_eq_sum_range (fun t=>((H.frames t).filter (fun y=>decide (H.old t y))).length) H.dates
  have visited_eq:H.rowCost H.allRows = ∑i:Fin H.dates,(visited (splaySeq H.initial H.word i.castSucc) (H.word i)).length:=by
    unfold rowCost allRows
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _=>congrArg List.length (congrArg (fun t=>visited t (H.word i)) (H.state_agrees i)))
  have eq:(∑j:Fin H.dates,(H.strictMarks j).card) = ∑j:Fin H.dates,
      (Date.marks (Transfer.heights H.initial H.word j.castSucc) (splaySeq H.initial H.word j.castSucc) (H.word j)).card:=by
    apply sum_congr rfl
    intro i _
    simp only [strictMarks,stamps,H.state_agrees i]
  have virgin:=H.virgin_total
  rw [←visited_eq,←eq] at whole
  omega

theorem cost_of_loss_receipts :
    H.rowCost H.allRows ≤ 97*H.dates+4*∑j:Fin H.dates,(H.lossReceipts j).card := by
  have clock := H.cost_of_history_and_loss_receipts
  have historical := H.historical_nineteen
  omega

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.cost_of_loss_receipts
