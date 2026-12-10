import SplayLaminar.SparseRetainedBudget
import SplayLaminar.RetainedColorPool

/-! Local sparse costs split over the retained coarse intervals. Rank
groups and historical partner receipts are each counted once. -/
namespace SplayLaminar.Preorder.PartialExecution
open Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (E:PartialExecution)

def maskKept (R:Finset Nat) (i:Fin E.dates) :=
  if i.val∈E.skeleton.rowsOf R then E.names i else ∅

def maskContacts (R D:Finset Nat) (W:Finset (Fin E.dates)) :=
  ∑i∈W,((E.maskKept R i).image (color D)).card

def maskPartners (R:Finset Nat) (W:Finset (Fin E.dates)) :=
  ∑i∈W,∑y∈E.maskKept R i,E.fee (i.val,y)

def maskVolume (R:Finset Nat) (W:Finset (Fin E.dates)) :=
  ∑i∈W,(E.maskKept R i).card

theorem mask_fiber (R:Finset Nat) (c:Nat) (i:Fin E.dates) :
    E.maskNames R c i=(E.maskKept R i).filter (fun y=>color (E.skeleton.forkNames R) y=c) := by
  by_cases keep:i.val∈E.skeleton.rowsOf R <;> simp [maskNames,maskKept,keep]

theorem mask_fine_partition (R D:Finset Nat) (sub:E.skeleton.forkNames R⊆D) (W:Finset (Fin E.dates)) :
    (∑c∈atoms (E.skeleton.forkNames R),∑i∈W,E.maskSites R c (color D) i)=E.maskContacts R D W := by
  rw [sum_comm]
  exact sum_congr rfl (fun i _=>by simp only [maskSites,E.mask_fiber];exact Execution.refined_palette sub _)

private theorem mask_rich_partition (R:Finset Nat) (i:Fin E.dates) :
    (∑c∈atoms (E.skeleton.forkNames R),E.maskRich R c i)=((E.maskKept R i).image (color (E.skeleton.forkNames R))).card := by
  let D:=E.skeleton.forkNames R
  let A:=E.maskKept R i
  have eq (c:Nat) : E.maskRich R c i=if c∈A.image (color D) then 1 else 0 := by
    simp only [maskRich,E.mask_fiber,filter_nonempty_iff,mem_image,D,A]
  simp_rw [eq]
  rw [←card_filter]
  congr 1
  ext c
  simp only [mem_filter]
  exact and_iff_right_of_imp (fun h=>by obtain ⟨x,_,rfl⟩:=mem_image.1 h;exact mem_range.2 (color_live D x))

private theorem mask_keys_partition (R:Finset Nat) (i:Fin E.dates) :
    (∑c∈atoms (E.skeleton.forkNames R),(E.maskNames R c i).card)=(E.maskKept R i).card := by
  simp only [E.mask_fiber]
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  exact filter_eq_self.2 (fun y _=>mem_range.2 (color_live (E.skeleton.forkNames R) y))

theorem mask_partner_partition (R:Finset Nat) (W:Finset (Fin E.dates)) :
    (∑c∈atoms (E.skeleton.forkNames R), ∑i∈W,E.maskPaid R c i)=E.maskPartners R W := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [maskPaid,E.mask_fiber]
  exact sum_fiberwise_of_maps_to (fun y (_:y∈E.maskKept R i)=>mem_range.2 (color_live (E.skeleton.forkNames R) y))
    (fun y=>E.fee (i.val,y))

theorem mask_budgets (R D:Finset Nat) (sub:E.skeleton.forkNames R⊆D) (W:Finset (Fin E.dates)) (rates:Execution.ColorRates) :
   (∑c∈atoms (E.skeleton.forkNames R),E.maskBudget R c (color D) W rates)≤
      rates.startup*(4*D.card+2)+rates.fee*(E.maskContacts R (E.skeleton.forkNames R) W+
        E.maskPartners R W+2*D.card+1)+E.maskVolume R W := by
  let G:=E.skeleton.forkNames R
  have size:(atoms G).card≤2*D.card+1:=by
    have order:=card_le_card sub
    simp only [atoms,card_range,G];omega
  have pal:(∑c∈atoms G,((E.maskOrigin R c).image (color D)).card)≤2*D.card+1:=by
    rw [show (∑c∈atoms G,((E.maskOrigin R c).image (color D)).card)=(E.initial.toKeyList.toFinset.image (color D)).card from
      Execution.refined_palette sub _]
    apply (card_le_card (t:=atoms D) ?_).trans_eq (card_range _)
    intro x xm
    obtain ⟨y,_,rfl⟩:=mem_image.1 xm
    exact mem_range.2 (color_live D y)
  have dates:(∑c∈atoms G,∑i∈W,E.maskRich R c i)=E.maskContacts R G W:=by
    rw [sum_comm];exact sum_congr rfl (fun i _=>E.mask_rich_partition R i)
  have names:(∑c∈atoms G,∑i∈W,(E.maskNames R c i).card)=E.maskVolume R W:=by
    rw [sum_comm];exact sum_congr rfl (fun i _=>E.mask_keys_partition R i)
  have part:=E.mask_partner_partition R W
  change (∑c∈atoms G,_)≤_
  simp only [maskBudget,sum_add_distrib,←mul_sum,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,dates,names]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.mul_le_mul_left _ (by dsimp [G] at *;omega)


theorem mask_original (R:Finset Nat) (i:Fin E.dates) : E.maskKept R i⊆E.names i := by
  by_cases keep:i.val∈E.skeleton.rowsOf R <;> simp [maskKept,keep]

theorem mask_receivers (R:Finset Nat) (W:Finset (Fin E.dates)) :
    E.maskPartners R W=∑i∈W,((E.maskKept R i)∩Gap.receiverSet E.initial E.word i).card := by
  apply sum_congr rfl
  intro i _
  have eq:(E.maskKept R i)∩Gap.receiverSet E.initial E.word i=
      (E.maskKept R i).filter (·∈Gap.receiverSet E.initial E.word i) := by ext y;simp
  rw [eq,card_filter]
  simp only [E.fee_at]

theorem mask_partners_bound (R:Finset Nat) (W:Finset (Fin E.dates)) :
    E.maskPartners R W≤12*E.dates := by
  rw [E.mask_receivers]
  exact (sum_le_sum (fun i (_:i∈W)=>card_le_card Finset.inter_subset_right)).trans
    ((sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)).trans
      (Gap.total_receipts E.word E.initialBST E.present E.skeleton.avoids231 E.skeleton.word_injective))

#print axioms mask_partners_bound
#print axioms mask_budgets
end
end SplayLaminar.Preorder.PartialExecution
