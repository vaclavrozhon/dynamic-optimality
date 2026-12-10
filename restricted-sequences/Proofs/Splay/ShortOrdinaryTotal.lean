import Splay.ShortOrdinary

namespace DequeSplay.Relaxed.Trace.ShortObservation
open DequeSplay.Relaxed.Cohort DequeSplay.Forest DequeSplay.CohortBudget Finset
variable {κ : Nat} {H : Trace κ}
noncomputable section
open Classical

private theorem partition_bound {X : Type*} [DecidableEq X] (E : Finset X) (D : Finset Nat)
    (key : X→Nat) (fee : X→Nat) :
    (∑t∈D,∑x∈E.filter (fun x=>key x=t),fee x) ≤ ∑x∈E,fee x := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun x _=>by by_cases m : key x∈D <;> simp [Finset.sum_ite_eq,m])

private theorem one_donor (H : Trace κ) (h : Nat→Nat) (p : Nat) :
    bill (paidRelease H p).ordinary (OwnerStep.loss h) ≤ (paidRelease H p).roundFee h+
      (∑o∈H.shortPool.filter (fun o=>o.left.donor=p),ActiveRow.priceShort h o) := by
  by_cases act : p<H.n ∧ H.op p=.pop p
  · let F:=track H p act.1 act.2
    let E:=H.shortPool.filter (fun o=>o.left.donor=p)
    let cost (t : Nat):=bill (F.activeRound t).ordinary (fun e=>OwnerStep.loss h ⟨p,e.1,e.2⟩)
    let fee (t : Nat):=∑o∈E.filter (fun o=>o.row=t),ActiveRow.priceShort h o
    have per (t) (m : t∈F.paidDates) : cost t≤h p+fee t :=by
      have yes:=(F.paid_mem.mp m).1
      obtain ⟨valid,start,_,⟨pop,_⟩,_⟩:=F.mem_dates.mp yes
      obtain ⟨pre,post,path⟩:=(F.date_path yes).1
      let a:=ActiveRow.ofFollow F (by omega : p<t) valid pop pre post path
      have this:=a.ordinary_row act.1 act.2 h rfl
      change cost t≤h p+∑o∈H.shortPool.filter (fun o=>o.left.donor=p ∧ o.row=t),ActiveRow.priceShort h o at this
      simpa only [fee,E,Finset.filter_filter] using this
    have nd : F.paidDates.Nodup:=((List.nodup_range (n:=H.n)).filter _).filter _
    have fees : bill F.paidDates fee≤∑o∈E,ActiveRow.priceShort h o :=by
      rw [bill,←List.sum_toFinset _ nd]
      exact partition_bound E _ _ _
    have eq : bill (paidRelease H p).ordinary (OwnerStep.loss h)=bill F.paidDates cost :=by
      simp only [paidRelease,dite_eq_left act,paidReleaseOf,Release.ordinary,bill_flatMap,bill_map]
      rfl
    have large : F.paidDates.length*h p≤(paidRelease H p).roundFee h :=by
      simp only [paidRelease,dite_eq_left act,paidReleaseOf,Release.roundFee,List.length_map]
      exact Nat.mul_le_mul_right _ (by change F.paidDates.length≤1+F.paidDates.length;omega)
    rw [eq]
    have sum:=bill_mono (xs:=F.paidDates) per
    rw [bill_add] at sum
    have con : bill F.paidDates (fun _=>h p)=F.paidDates.length*h p :=by simp [bill]
    rw [con] at sum
    exact sum.trans (Nat.add_le_add large fees)
  · simp [paidRelease,act,Release.ordinary,bill]

theorem ordinary_drops (H : Trace κ) (h : Nat→Nat) :
    bill (((List.range H.n).map (paidRelease H)).flatMap Release.ordinary) (OwnerStep.loss h) ≤
      bill ((List.range H.n).map (paidRelease H)) (Release.roundFee h)+
        (∑o∈H.shortPool,drop (capped h o.left.donor) (o.left.target,o.right.target)) := by
  rw [bill_flatMap,bill_map,bill_map]
  have b:=bill_mono (xs:=List.range H.n) (fun p _=>one_donor H h p)
  rw [bill_add] at b
  apply b.trans
  apply Nat.add_le_add_left
  rw [bill,←List.sum_toFinset _ (List.nodup_range (n:=H.n))]
  exact partition_bound H.shortPool _ (fun o=>o.left.donor) (ActiveRow.priceShort h)

#print axioms ordinary_drops
end
end DequeSplay.Relaxed.Trace.ShortObservation
