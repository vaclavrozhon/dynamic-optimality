import Splay.SummableDenseLoss
import Splay.SummableDenseSisters

/-! A width-uniform cover of every step between consecutive physical
owners. A unit failure pays on an early dense pair, a sparse/late internal
loss, or an actual external loss. All events refer to the original trace. -/
namespace DequeSplay.Relaxed.Trace.Summable
open Finset Forest CohortBudget
noncomputable section
open Classical
variable {κ : Nat} {H : Trace κ}

private theorem paid_witness {o : OwnerStep} (v : o.old<H.n) (pop : H.op o.old=.pop o.old)
    (m : o∈(Cohort.paidRelease H o.old).ordinary) :
    ∃t∈(Cohort.track H o.old v pop).paidDates,
      (o.next,o.target)∈((Cohort.track H o.old v pop).activeRound t).ordinary := by
  have active : o.old<H.n ∧ H.op o.old=.pop o.old := ⟨v,pop⟩
  simp only [Cohort.paidRelease,dite_eq_left active,Cohort.paidReleaseOf,Release.ordinary] at m
  obtain ⟨a,am,inside⟩:=List.mem_flatMap.mp m
  obtain ⟨t,tm,rfl⟩:=List.mem_map.mp am
  obtain ⟨⟨x,y⟩,xy,same⟩:=List.mem_map.mp inside
  have one := congrArg OwnerStep.next same
  have two := congrArg OwnerStep.target same
  exact ⟨t,tm,by simpa only [←one,←two] using xy⟩

private theorem pooled_remainder (H : Trace κ) (d b : Nat) (hd : 0<d) (hb : 0<b)
    (S : Finset OwnerStep) (inside : ∀q∈S,H.OwnerTransition q ∧ q∈(Cohort.paidRelease H q.old).ordinary ∧
      ¬Cohort.DenseYoung H d (d*b) q) :
    d*b*S.card≤b*volume H+d*H.cost := by
  let N (p : Nat) := (Cohort.names H p p).length
  have per (p : Nat) (pm : p∈range H.n) : d*b*(S.filter (fun q=>q.old=p)).card≤
      b*residentVolume H p+d*N p := by
    let T:=S.filter (fun q=>q.old=p)
    rcases T.eq_empty_or_nonempty with none|⟨u,um⟩
    · change d*b*T.card≤_; simp [none]
    have prop (q) (m : q∈T) := inside q (mem_filter.mp m).1
    have up: u.old=p := (mem_filter.mp um).2
    have valid:=mem_range.mp pm
    have isPop : H.op p=.pop p := up ▸ (Cohort.owner_real_bound (prop u um).1).2
    let F:=Cohort.track H p valid isPop
    let E:=T.image OwnerStep.target
    have size : E.card=T.card := Finset.card_image_of_injOn (by
      intro q qm r rm eq
      exact Cohort.transition_by_old_target (prop q qm).1 (prop r rm).1
        ((mem_filter.mp qm).2.trans (mem_filter.mp rm).2.symm) eq)
    have billed:=remaining_names F d b hd hb E (by
      intro z zm
      obtain ⟨q,qm,rfl⟩:=mem_image.mp zm
      obtain ⟨_,ord,old⟩:=prop q qm
      have eq : q.old=p := (mem_filter.mp qm).2
      cases eq
      obtain ⟨t,paid,inner⟩:=paid_witness valid isPop ord
      have gone:=ordinary_lost F paid inner
      exact ⟨t,paid,fun young=>old ⟨valid,isPop,t,young,inner⟩,gone⟩)
    rw [size] at billed
    exact billed
  have grouped:=Finset.card_eq_sum_card_fiberwise (s:=S) (t:=range H.n) (f:=OwnerStep.old) (by
    intro q qm; exact mem_range.mpr (Cohort.owner_real_bound (inside q qm).1).1)
  have all:=Finset.sum_le_sum per
  rw [←Finset.mul_sum,←grouped,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at all
  have counts:=Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset H.Receipt) (range H.n) Receipt.donor
  have limit : (univ : Finset H.Receipt).filter (fun e=>e.donor∈range H.n)=univ := by ext e; simp [e.valid]
  rw [limit,Finset.card_univ] at counts
  have names := Finset.sum_congr rfl (fun p (m:p∈range H.n)=>Cohort.names_length H (mem_range.mp m))
  have ns : (∑p∈range H.n,N p) ≤ H.cost := by
    dsimp [N]
    rw [names,counts]
    exact H.all_receipts_cost.1.trans H.rawPairs_length.le
  exact all.trans (Nat.add_le_add (Nat.mul_le_mul_left b (resident_volume H)) (Nat.mul_le_mul_left d ns))

theorem dense_partition (H : Trace κ) (d b : Nat) (hd : 0<d) (hb : 0<b) :
    ∃early rest : List OwnerStep,
      (steps H.ownerColumns).Subperm (early++rest++Cohort.paidExternal H) ∧
      (early.map OwnerStep.sister).Subperm ((List.replicate (d*b) H.rawPairs).flatten) ∧
      d*b*rest.length≤b*volume H+d*H.cost ∧
      (early.map OwnerStep.current).Subperm H.rawPairs := by
  let young:=Cohort.denseYoungSteps H d (d*b)
  let rest:=(steps H.ownerColumns).filter (fun q=>decide (q∈(Cohort.paidRelease H q.old).ordinary ∧
    ¬Cohort.DenseYoung H d (d*b) q))
  refine ⟨young,rest,H.steps_nodup.subperm ?_,Cohort.dense_young_sisters H d (d*b),?_,?_⟩
  · intro q qm
    by_cases isYoung : Cohort.DenseYoung H d (d*b) q
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨qm,by simpa using isYoung⟩))
    by_cases ord : q∈(Cohort.paidRelease H q.old).ordinary
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨qm,by simpa using And.intro ord isYoung⟩))
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨qm,by simpa using ord⟩)
  · have bound:=pooled_remainder H d b hd hb rest.toFinset (by
      intro q qm
      obtain ⟨m,st⟩:=List.mem_filter.mp (List.mem_toFinset.mp qm)
      exact ⟨(H.owner_step_iff q).mp m,of_decide_eq_true st⟩)
    have nd : rest.Nodup := H.steps_nodup.filter _
    simpa only [List.toFinset_card_of_nodup nd] using bound
  · exact ((List.filter_sublist ..).map OwnerStep.current).subperm.trans H.current_subperm

#print axioms dense_partition
end
end DequeSplay.Relaxed.Trace.Summable
