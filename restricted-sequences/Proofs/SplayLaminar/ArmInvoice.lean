import SplayLaminar.RightCost
import SplayLaminar.TailRows
import Mathlib.Tactic

/-! Projecting a real, possibly time-dependent left or right arm does
not duplicate a positive-date or old-mate invoice. This arithmetic uses
only the actual work, the unlabelled physical far and own bounds, and
the one-dimensional owner census. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

theorem interval_submass {D : Finset Nat} {c l h lo hi : Nat} (span : H.AtomInterval D c l h)
    (inc : ∀x∈H.initial,lo≤x→x≤hi→l≤x ∧ x≤h) :
    (H.initial.toKeyList.filter (inRange lo hi)).length ≤ H.atomSize D c := by
  rw [←H.interval_mass span]
  have unique := ((IsBST_iff_toKeyList_sorted _).1 H.initialBST).imp (fun h=>Nat.ne_of_lt h)
  rw [←List.toFinset_card_of_nodup (unique.filter _),←List.toFinset_card_of_nodup (unique.filter _)]
  apply card_le_card
  intro x xm
  obtain ⟨mem,range⟩ := List.mem_filter.1 (List.mem_toFinset.1 xm)
  have current : lo≤x ∧ x≤hi := of_decide_eq_true range
  exact List.mem_toFinset.2 (List.mem_filter.2 ⟨mem,decide_eq_true (inc _ (mem_iff_mem_toKeyList.2 mem) current.1 current.2)⟩)

theorem arm_invoice {C c population : Nat} (R : Finset Nat) (S : Finset (Fin H.dates)) (lo hi : Fin H.dates→Nat)
    (far own : Fin H.dates→Prop) [DecidablePred far] [DecidablePred own]
    (base : population ≤ H.atomSize (H.forkNames R) c)
    (live : ∀i∈S,∀y∈rowHits H.initial H.word i (lo i) (hi i),i.val∈H.rowsOf R ∧ H.Alive R c i.val y)
    (selected : ∀i∈S,¬far i → own i → i.val∈H.atomOwners R c ∧ rowHits H.initial H.word i (lo i) (hi i)≠[])
    (rawFar :
      (∑i∈S,if far i then (rowHits H.initial H.word i (lo i) (hi i)).length else 0) ≤
      3*population+∑i∈S,if far i then 7*positive H.initial H.word i (lo i) (hi i)+
        (receiptKeys H.initial H.word i (lo i) (hi i)).card else if own i then 5 else 0)
    (all : (∑i∈S,(rowHits H.initial H.word i (lo i) (hi i)).length) ≤
      (32*C+1)*(population+∑i∈S,if far i then (rowHits H.initial H.word i (lo i) (hi i)).length
        else if own i then H.ownTax R i.val else 0)) :
    (∑i∈S,(rowHits H.initial H.word i (lo i) (hi i)).length) ≤ (32*C+1)*H.properBudget R c := by
  let D:=H.forkNames R
  let K:=H.rowsOf R
  let hits:=fun i=>(rowHits H.initial H.word i (lo i) (hi i)).length
  let pos:=fun i=>positive H.initial H.word i (lo i) (hi i)
  let historic:=fun i=>(receiptKeys H.initial H.word i (lo i) (hi i)).card
  let seen:=fun i=>if far i then hits i else 0
  let tax:=fun i : Fin H.dates=>if i.val∈H.atomOwners R c then H.ownTax R i.val else 0
  have active:=H.interval_positive_sum S R c lo hi live
  have old:=H.interval_receipt_sum S D K c lo hi (fun i im y ym=>⟨(live i im y ym).1,(live i im y ym).2.1⟩)
  have owner:=H.own_tax_sum S R c
  change (∑i∈S,pos i) ≤ _ at active
  change (∑i∈S,historic i) ≤ _ at old
  change (∑i∈S,tax i) ≤ _ at owner
  have sumFar := sum_le_sum (s:=S) (fun i im=>show
    (if far i then 7*pos i+historic i else if own i then 5 else 0) ≤ 7*pos i+historic i from by
    by_cases fl : far i
    · simp [fl]
    by_cases present : own i
    · have one : pos i=1 := ite_eq_right ((selected i im fl present).2)
      simp [fl,present,one];omega
    · simp [fl,present])
  rw [sum_add_distrib,←Finset.mul_sum] at sumFar
  have boundFar : (∑i∈S,seen i) ≤ 3*H.atomSize D c+7*H.atomDates D K c+H.atomPartners D K c := by
    change (∑i∈S,seen i) ≤ 3*population+∑i∈S,if far i then 7*pos i+historic i else if own i then 5 else 0 at rawFar
    change population≤H.atomSize D c at base
    change (∑i∈S,pos i) ≤ H.atomDates D K c at active
    omega
  have sumAll := sum_le_sum (s:=S) (fun i im=>show
    (if far i then hits i else if own i then H.ownTax R i.val else 0) ≤ seen i+tax i from by
    by_cases fl : far i
    · simp [seen,fl]
    by_cases present : own i
    · simp [fl,present,seen,tax,(selected i im fl present).1]
    · simp [fl,present,seen])
  rw [sum_add_distrib] at sumAll
  apply all.trans (Nat.mul_le_mul_left _ ?_)
  change population+(∑i∈S,if far i then hits i else if own i then H.ownTax R i.val else 0)≤H.properBudget R c
  change H.atomHistory D K c+H.atomRetirements D R c+2*H.atomDates D K c≥(∑i∈S,tax i) at owner
  change population≤H.atomSize D c at base
  change _≤4*H.atomSize D c+9*H.atomDates D K c+H.atomPartners D K c+H.atomHistory D K c+H.atomRetirements D R c
  omega

#print axioms arm_invoice
end
end SplayLaminar.Preorder.Execution
