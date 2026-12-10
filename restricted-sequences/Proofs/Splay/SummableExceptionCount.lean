import Splay.SummableExceptions

namespace DequeSplay.Relaxed.Cohort
open CohortBudget Trace.Summable
variable {κ : Nat}

noncomputable def externalCount (H : Trace κ) (p : Nat) := ((paidExternal H).filter (fun q=>q.old==p)).length

theorem external_count (H : Trace κ) (p L : Nat) : externalCount H p≤L+1+3*(largeDates H p L).card := by
  classical
  by_cases release : p<H.n ∧ H.op p=.pop p
  · have pos (valid : p<H.n) (pop : H.op p=.pop p) :
        ((paidExternal H).filter (fun q=>q.old==p)).length ≤ L+1+3*(largeDates H p L).card := by
      classical
      let F := track H p valid pop
      let es := (Cohort.paidExternal H).filter (fun q=>q.old==p)
      have step (q) (m : q∈es) : H.OwnerTransition q ∧ q.old=p ∧ q∉(paidRelease H q.old).ordinary := by
        rcases List.mem_filter.mp m with ⟨n,eq⟩
        rcases List.mem_filter.mp n with ⟨orig,notOrd⟩
        exact ⟨(H.owner_step_iff q).mp orig,by simpa using eq,by simpa using notOrd⟩
      have nd : es.Nodup := (H.steps_nodup.filter _).filter _
      let E := es.toFinset.image OwnerStep.target
      have unique : Set.InjOn OwnerStep.target (↑es.toFinset) := by
        intro a ma b mb eq
        obtain ⟨sa,ao,_⟩ := step a (List.mem_toFinset.mp ma)
        obtain ⟨sb,bo,_⟩ := step b (List.mem_toFinset.mp mb)
        exact transition_by_old_target sa sb (ao.trans bo.symm) eq
      have exactSize : E.card=es.length :=
        (Finset.card_image_of_injOn unique).trans (List.toFinset_card_of_nodup nd)
      have paid (y : Nat) (mem : y∈E) : ∃t,t<H.n ∧ t<y ∧ F.BadExit t y := by
        obtain ⟨q,m,rfl⟩ := Finset.mem_image.mp mem
        obtain ⟨h,eq,no⟩ := step q (List.mem_toFinset.mp m)
        subst p
        obtain ⟨t,lo,tH,live,_,out|⟨date,ordinary⟩⟩:=owner_exit_real h valid pop
        · exact ⟨t,tH,owner_exit_lives h F lo tH live,out⟩
        · exact (no (paid_ordinary_in_release valid pop date ordinary)).elim
      have bound := outside_fees F L E (fun y m=>by
        obtain ⟨t,_,ty,ex⟩:=paid y m
        exact ⟨t,ty,ex⟩)
      simpa only [exactSize,es] using bound
    exact pos release.1 release.2
  · have none : ((paidExternal H).filter (fun q=>q.old==p))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z zm
      obtain ⟨mem,eq⟩:=List.mem_filter.mp zm
      have owner:=owner_real_bound ((H.owner_step_iff z).mp (List.mem_filter.mp mem).1)
      exact release (by simpa [show z.old=p from of_decide_eq_true (by simpa using eq)] using owner)
    simp [externalCount,none]

theorem release_date_price (H : Trace κ) (p L : Nat) :
    (paidRelease H p).rounds.length≤L+(largeDates H p L).card := by
  classical
  by_cases active : p<H.n ∧ H.op p=.pop p
  · simpa only [paidRelease,dite_eq_left active,paidReleaseOf,List.length_map] using
      date_fees (track H p active.1 active.2) L
  · simp [paidRelease,active]

#print axioms external_count
#print axioms release_date_price
end DequeSplay.Relaxed.Cohort
