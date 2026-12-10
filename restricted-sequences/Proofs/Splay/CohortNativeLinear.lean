import Splay.CohortSignedDecay
import Splay.CohortOldNames

/-! The active-descents estimate is unconditional on the physical trace.
The remaining finite-cover formulation below keeps the exit and age constants
independent and puts the single global constant before the execution. -/
namespace DequeSplay.Trace
open CohortBudget

theorem cohort_active_small :
    Small (fun H : Trace=>H.cohortAccount.activeDescents)
      (fun H=>H.cohortAccount.work) (fun H=>H.cohortAccount.input) :=
  cohort_active_of_subrun 2 (fun _ Z e=>DropSite.old_names_log Z e)

def ExitCovered (H : Trace) (B : Nat) : Prop :=
  ∃ exits : List OwnerStep,
    (steps H.ownerColumns).Subperm
      ((((List.range H.n).map (Cohort.release H)).flatMap Release.ordinary) ++ exits) ∧
    (exits.map OwnerStep.old).Subperm (exitCopies B ((List.range H.n).map (Cohort.release H)))

def YoungCovered (H : Trace) (B : Nat) : Prop :=
  ∀ a : Nat, ∃ young rest : List OwnerStep,
    (steps H.ownerColumns).Subperm (young++rest) ∧
    (young.map OwnerStep.current).Subperm H.rawPairs ∧
    (young.map OwnerStep.sister).Subperm ((List.replicate a H.rawPairs).flatten) ∧
    rest.length ≤ B*(a+2)*(2*H.n)+H.cost/2^a

theorem native_of_exit_covers (B₁ B₂ : Nat) (exit : ∀H,ExitCovered H B₁)
    (young : ∀H,YoungCovered H B₂) : ∃C : Nat,∀H : Trace,H.cost≤C*H.n := by
  let B := max B₁ B₂
  apply actual_linear_of_covers B _ cohort_active_small
  intro H
  constructor
  · obtain ⟨xs,cv,fee⟩ := exit H
    refine ⟨xs,cv,fee.trans ?_⟩
    apply List.Sublist.subperm
    apply List.Sublist.flatMap_right
    intro r _
    apply (List.replicate_sublist_replicate _).mpr
    exact Nat.mul_le_mul_right _ (Nat.le_max_left ..)
  · intro a
    obtain ⟨ys,rs,cv,paid,prev,bound⟩ := young H a
    refine ⟨ys,rs,cv,paid,prev,?_⟩
    rw [account_input,account_work]
    exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_max_right ..))) _)

end DequeSplay.Trace
