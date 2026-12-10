import Splay.RelaxedExitPrefix

/-! Account for every nonordinary transition in the chronological true-owner
columns of a literal RootForest trace. All nonordinary names charged to a
donor are distinct. The sum over donors therefore preserves multiplicity. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open CohortBudget

noncomputable def externalSteps (H : Trace κ) :=
  (steps H.ownerColumns).filter (fun q=>decide (q∉(release H q.old).ordinary))

private theorem release_donor_all (H : Trace κ) (p : Nat) : (release H p).donor=p := by
  unfold release; split <;> rfl

private theorem physical_exit_local (H : Trace κ) (p : Nat) (valid : p<H.n)
    (pop : H.op p=.pop p) :
    ((externalSteps H).filter (fun q=>q.old==p)).length ≤ (κ+4)*(1+(release H p).rounds.length) := by
  classical
  let F := track H p valid pop
  let es := (externalSteps H).filter (fun q=>q.old==p)
  have step (q) (m : q∈es) : H.OwnerTransition q ∧ q.old=p ∧ q∉(release H q.old).ordinary := by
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
  have paid (y : Nat) (mem : y∈E) : ∃t,t<H.n ∧ F.BadExit t y := by
    obtain ⟨q,m,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨h,eq,no⟩ := step q (List.mem_toFinset.mp m)
    subst p
    exact exit_or_ordinary h valid pop no
  have bound := F.bad_prefix_card H.n E paid
  have allDates : (F.dates.filter (·<H.n))=F.dates :=
    List.filter_eq_self.mpr (fun t m=>by simpa using (F.mem_dates.mp m).1)
  have yes : p<H.n ∧ H.op p=.pop p := ⟨valid,pop⟩
  simpa only [exactSize,allDates,release,dite_eq_left yes,releaseOf,List.length_map,F,es] using bound

private theorem contains_piece {α β : Type} (f : α→List β) {xs : List α} {x}
    (m : x∈xs) : (f x).Sublist (xs.flatMap f) := by
  simpa only [List.flatMap] using List.sublist_flatten_of_mem (List.mem_map.mpr ⟨x,m,rfl⟩ : f x∈xs.map f)

/-- A uniform bound for all actual column steps, with the same constant
available to the companion young-age account. -/
theorem physical_all (H : Trace κ) (B : Nat) (enough : κ+4≤B) :
    ∃exits : List OwnerStep,
      (steps H.ownerColumns).Subperm
        ((((List.range H.n).map (release H)).flatMap Release.ordinary) ++ exits) ∧
      (exits.map OwnerStep.old).Subperm (exitCopies B ((List.range H.n).map (release H))) := by
  classical
  refine ⟨externalSteps H,H.steps_nodup.subperm ?_,List.subperm_iff_count.mpr ?_⟩
  · intro q m
    by_cases paid : q∈(release H q.old).ordinary
    · have v := (owner_real_bound ((H.owner_step_iff q).mp m)).1
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨q.old,List.mem_range.mpr v,rfl⟩,paid⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨m,by simpa using paid⟩)
  · intro p
    by_cases present : p∈(externalSteps H).map OwnerStep.old
    · obtain ⟨q,m,eq⟩ := List.mem_map.mp present
      have owned := (H.owner_step_iff q).mp (List.mem_filter.mp m).1
      obtain ⟨valid,pop⟩ := owner_real_bound owned
      rw [eq] at valid pop
      have cost := physical_exit_local H p valid pop
      have lc : List.count p ((externalSteps H).map OwnerStep.old) =
          ((externalSteps H).filter (fun q=>q.old==p)).length := by
        simp only [List.count_eq_length_filter,List.filter_map,List.length_map]; rfl
      have donor := release_donor_all H p
      let r := release H p
      have contains := contains_piece (fun s : Release=>List.replicate (B*(1+s.rounds.length)) s.donor)
          (List.mem_map.mpr ⟨p,List.mem_range.mpr valid,rfl⟩ :
            r∈(List.range H.n).map (release H))
      have low := List.subperm_iff_count.mp contains.subperm p
      change List.count p (List.replicate (B*(1+r.rounds.length)) r.donor) ≤ _ at low
      have fee : List.count p (List.replicate (B*(1+r.rounds.length)) r.donor)=B*(1+r.rounds.length) := by
        simp [r,donor]
      rw [fee] at low
      rw [lc]
      exact cost.trans ((Nat.mul_le_mul_right (1+r.rounds.length) enough).trans low)
    · simp [List.count_eq_zero_of_not_mem present]
/-- The cumulative signed negative part of the literal owner columns. -/
theorem physical_all_negative (H : Trace κ) (h : Nat→Nat) :
    let rs := (List.range H.n).map (release H)
    columnDrops h H.ownerColumns ≤ (κ+4+1)*bill rs (Release.roundFee h) + bill rs (Release.descents h) := by
  obtain ⟨exits,covers,copies⟩ := physical_all H (κ+4) le_rfl
  exact all_negative h (κ+4) H.ownerColumns _ exits covers copies
end DequeSplay.Relaxed.Cohort
