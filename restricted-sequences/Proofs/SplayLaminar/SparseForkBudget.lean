import SplayLaminar.SparseAtomInvoice

/-! Sum all atom ledgers. The incidence tariff counts one fee for the
occupied color of each query and each physical wall receipt. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

def palette := range (2*E.forks.card+1)

theorem real_color (y : Nat) : E.atom y∈E.palette:=mem_range.2 (color_live E.forks y)

theorem live_partition (i : Fin E.dates) : (∑c∈E.palette,(E.liveNames c i).card)=(E.names i).card := by
  unfold liveNames
  rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.2 (fun y _=>E.real_color y)]

theorem total_population : (∑c∈E.palette,E.population c)=E.initial.num_nodes := by
  have uniq:=((IsBST_iff_toKeyList_sorted _).1 E.initialBST).imp (fun h=>ne_of_lt h)
  have count (c : Nat) : E.population c=(E.initial.toKeyList.toFinset.filter (fun y=>E.atom y=c)).card:=by
    rw [population,←List.toFinset_card_of_nodup (uniq.filter _)]
    congr 1
    ext y
    simp
  simp_rw [count]
  rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.2 (fun x _=>E.real_color x),
    List.toFinset_card_of_nodup uniq,num_nodes_eq_length_toKeyList]

theorem occupied_partition (i : Fin E.dates) :
    (∑c∈E.palette,E.occupied c i)=((E.names i).image E.atom).card := by
  have eq (c : Nat) : E.occupied c i=(if c∈(E.names i).image E.atom then 1 else 0):=by
    unfold occupied liveNames
    have test : ((E.names i).filter (fun y=>E.atom y=c)).Nonempty ↔ c∈(E.names i).image E.atom :=by
      simp only [filter_nonempty_iff,mem_image]
    simp only [test]
  simp_rw [eq]
  rw [←card_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨And.right,fun h=>⟨by obtain ⟨y,_,rfl⟩:=mem_image.1 h;exact E.real_color y,h⟩⟩

theorem toll_partition (i : Fin E.dates) :
    (∑c∈E.palette,E.toll c i)≤7*((E.names i).image E.atom).card+
      (Gap.receiverSet E.initial E.word i).card+(E.ownBill i+5) := by
  have fee :(∑c∈E.palette,∑y∈E.liveNames c i,E.fee (i.val,y))=∑y∈E.names i,E.fee (i.val,y):=
    sum_fiberwise_of_maps_to (fun x _=>E.real_color x) _
  have limit :(∑y∈E.names i,E.fee (i.val,y))≤(Gap.receiverSet E.initial E.word i).card:=by
    simp_rw [E.fee_at]
    rw [←card_filter]
    exact card_le_card (fun y h=>(mem_filter.1 h).2)
  have query :(∑c∈E.palette,if E.atom (E.word i)=c then E.ownBill i+5 else 0)=E.ownBill i+5:=by
    simp [E.real_color (E.word i)]
  simp only [toll,sum_add_distrib,←mul_sum,E.occupied_partition,fee,query]
  omega

theorem support_size : E.support.card≤E.initial.num_nodes:=by
  have sub:E.support⊆E.initial.toKeyList.toFinset:=by
    intro y ym
    obtain ⟨i,_,m⟩:=mem_biUnion.1 ym
    exact List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (visited_mem (List.mem_toFinset.1 m)))
  rw [num_nodes_eq_length_toKeyList]
  exact (card_le_card sub).trans (List.toFinset_card_le _)

theorem all_budgets : (∑c∈E.palette,E.budget c)≤8*E.initial.num_nodes+7*E.contacts E.forks+23*E.dates := by
  have split: (∑c∈E.palette,E.budget c)=4*E.initial.num_nodes+∑i : Fin E.dates,∑c∈E.palette,E.toll c i:=by
    unfold budget
    rw [sum_add_distrib,←mul_sum,E.total_population,sum_comm]
  have count:=sum_le_sum (s:=univ) (fun i _=>E.toll_partition i)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at count
  change _ ≤ 7*E.contacts E.forks+(∑i : Fin E.dates,(Gap.receiverSet E.initial E.word i).card)+
    ((∑i : Fin E.dates,E.ownBill i)+E.dates*5) at count
  have wall:=Gap.total_receipts E.word E.initialBST E.present E.skeleton.avoids231 E.skeleton.word_injective
  change (∑i : Fin E.dates,(Gap.receiverSet E.initial E.word i).card)≤12*E.dates at wall
  have owned:=E.own_bill_total
  have original:=E.support_size
  rw [split]
  omega

#print axioms all_budgets
end
end SplayLaminar.Preorder.PartialExecution
