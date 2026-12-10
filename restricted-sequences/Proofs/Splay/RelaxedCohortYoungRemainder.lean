import Splay.RelaxedCohortYoung
import Splay.RelaxedExitPrefix
import Splay.RelaxedAccountActual
/-! Pay the non-young owner transitions donor by donor. Before the
cut the exceptional names inject into three slots per active round.
After the cut all surviving transitions have distinct live target names. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open CohortBudget
noncomputable section
open Classical

theorem early_filtered_length {H : Trace κ} {s seed} (F : Follow H s seed) (a : Nat) :
    (F.dates.filter (·<F.cutoff a)).length≤a+(κ+2) := by
  let D := F.dates.filter (·<F.cutoff a)
  have sub : D.toFinset ⊆ (F.earlyDates a).toFinset := by
    intro t ht
    exact List.mem_toFinset.mpr ((F.young_window a).1 t |>.mpr
      (by simpa [D] using List.mem_toFinset.mp ht))
  have bill := (List.toFinset_card_of_nodup ((List.Nodup.filter _ List.nodup_range : F.dates.Nodup).filter (·<F.cutoff a))).symm.le
  exact bill.trans ((Finset.card_le_card sub).trans ((List.toFinset_card_le (l:=F.earlyDates a)).trans (F.early_length a)))

theorem old_donor_count {H : Trace κ} {p a : Nat} (U : Finset OwnerStep)
    (valid : ∀q∈U,H.OwnerTransition q ∧ q.old=p ∧ ¬Young H a q) :
    U.card≤(κ+4)*(1+(a+(κ+2)))+(release H p).children.length/2^a := by
  classical
  rcases U.eq_empty_or_nonempty with rfl|⟨v,vm⟩
  · simp
  obtain ⟨ownV,donV,_⟩ := valid v vm
  have pp : p<H.n ∧ H.op p=.pop p := by simpa [donV] using owner_real_bound ownV
  obtain ⟨pBound,pop⟩ := pp
  clear donV
  let F := track H p pBound pop
  let E := U.image OwnerStep.target
  let B := E.filter (fun y=>∃t,t<F.cutoff a ∧ F.BadExit t y)
  have card : E.card=U.card := Finset.card_image_of_injOn (by
    intro q mq r mr same
    obtain ⟨oq,dq,_⟩ := valid q mq
    obtain ⟨orr,dr,_⟩ := valid r mr
    exact transition_by_old_target oq orr (dq.trans dr.symm) same)
  have window := F.young_window a
  have reached : p+1≤F.cutoff a := by
    rcases window.2.2 with last|⟨_,m⟩
    · omega
    · exact (F.mem_dates.mp m).2.1
  have cover : E⊆B∪(F.members (F.cutoff a)).toFinset := by
    intro y h
    obtain ⟨q,qmem,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨oq,dq,no⟩ := valid q qmem
    subst p
    obtain ⟨t,_,tv,live,_,out⟩ := owner_exit_real oq pBound pop
    by_cases early : t<F.cutoff a
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image_of_mem _ qmem,t,early,?_⟩
      rcases out with bad|⟨date,pair⟩
      · exact bad
      · exact (no ⟨pBound,pop,t,(window.1 t).mpr ⟨date,early⟩,pair⟩).elim
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
        ((F.shrinks reached (by omega) (by omega : t≤H.n)).subset live))
  have before := F.bad_prefix_card (F.cutoff a) B (fun _ m=>(Finset.mem_filter.mp m).2)
  have cheap := early_filtered_length F a
  have tail := F.cutoff_size a (by omega)
  have final := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have uniq := List.toFinset_card_le (l:=F.members (F.cutoff a))
  have real : (release H p).children=names H p p := by
    simp [release,pBound,pop,releaseOf]
  rw [real]
  have normalized:=Nat.mul_le_mul_left (κ+4) (Nat.add_le_add_left cheap 1)
  omega

theorem older_length (H : Trace κ) (a : Nat) :
    (olderSteps H a).length ≤ ((κ+4)*(1+(a+(κ+2))))*H.n + H.cohortAccount.work/2^a := by
  let L := olderSteps H a
  let S := L.toFinset
  let d (p : Nat) := (release H p).children.length
  have members {q} (h : q∈S) : H.OwnerTransition q ∧ ¬Young H a q := by
    obtain ⟨owned,no⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    exact ⟨(H.owner_step_iff _).1 owned,of_decide_eq_true no⟩
  have nodup : L.Nodup := (H.steps_nodup).filter _
  have sum := Finset.card_eq_sum_card_fiberwise (s:=S) (f:=OwnerStep.old) (t:=Finset.range H.n)
    (fun q m=>Finset.mem_range.mpr (owner_real_bound (members m).1).1)
  have cap := Finset.sum_le_sum (s:=Finset.range H.n) (f:=fun p=>(S.filter (fun q=>q.old=p)).card)
    (g:=fun p=>(κ+4)*(1+(a+(κ+2)))+d p/2^a) (fun p _=>old_donor_count _ (by
      intro q qm; obtain ⟨m,atP⟩ := Finset.mem_filter.mp qm
      exact ⟨(members m).1,atP,(members m).2⟩))
  have child := H.cohortAccount.childMass
  rw [H.account_releases,bill_map] at child
  have ls := List.sum_toFinset d (List.nodup_range (n:=H.n))
  have range : (List.range H.n).toFinset=Finset.range H.n := by ext; simp
  rw [range] at ls
  have volume : (∑p∈Finset.range H.n,d p) ≤ H.cohortAccount.work :=
    ls.le.trans child
  have group : (∑p∈Finset.range H.n,d p/2^a) ≤ H.cohortAccount.work/2^a := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun p _=>Nat.div_mul_le_self (d p) (2^a))).trans volume
  rw [Finset.sum_add_distrib] at cap
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_comm H.n] at cap
  have result := (List.toFinset_card_of_nodup nodup).symm.le.trans ((Nat.le_of_eq sum).trans cap)
  exact result.trans (Nat.add_le_add_left group _)

end
end DequeSplay.Relaxed.Cohort
