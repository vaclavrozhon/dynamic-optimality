import Splay.RelaxedAccount
import Splay.RelaxedNonGrowth
import Splay.RelaxedColumns
import Splay.RelaxedCohortCounts

/-! The fixed-defect account extracted from an arbitrary actual dated run.
There is one release slot per physical date, one column per death name,
and one entry per actual comparison. -/
namespace DequeSplay.Relaxed.Trace
open DequeSplay.CohortBudget
variable {κ : Nat}

noncomputable def cohortAccount (H : Trace κ) : DefectAccount (κ+2) where
  input := 2*H.n
  raw := H.rawPairs
  columns := H.ownerColumns
  releases := (List.range H.n).map (Cohort.release H)
  far := H.activity
  height := rank H.activity
  power _ := Nat.log2_self_le (by omega)
  population := by
    simpa only [bill_map,Cohort.release_donor] using H.activity_budget
  childMass := by
    classical
    rw [bill_map]
    apply Nat.le_trans (bill_mono (fun p m => (Cohort.release_children H (List.mem_range.mp m)).le)) _
    apply Nat.le_trans _ H.all_receipts_cost.1
    let f := fun p=>((Finset.univ : Finset H.Receipt).filter (fun e=>e.donor=p)).card
    have rangeEq : (List.range H.n).toFinset=Finset.range H.n := by ext v;simp
    have ls := List.sum_toFinset f (List.nodup_range (n:=H.n))
    rw [rangeEq] at ls
    have cnt := Finset.card_eq_sum_card_fiberwise (f:=Receipt.donor) (s:=(Finset.univ : Finset H.Receipt))
      (t:=Finset.range H.n) (fun e _=>Finset.mem_range.mpr e.valid)
    simp only [Finset.card_univ] at cnt
    exact Nat.le_of_eq (ls.symm.trans cnt.symm)
  roundCount r m := by
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    exact Cohort.release_round_count H p
  columnEnds := by have c := H.owner_end_fee;omega
  nonpersistent := by have c := H.all_receipts_cost.2;rw [H.owner_mass];omega

@[simp] theorem account_input (H : Trace κ) : H.cohortAccount.input=2*H.n := rfl
@[simp] theorem account_work (H : Trace κ) : H.cohortAccount.work=H.cost := H.rawPairs_length
@[simp] theorem account_columns (H : Trace κ) : H.cohortAccount.columns=H.ownerColumns := rfl
@[simp] theorem account_releases (H : Trace κ) :
    H.cohortAccount.releases=(List.range H.n).map (Cohort.release H) := rfl
@[simp] theorem account_raw (H : Trace κ) : H.cohortAccount.raw=H.rawPairs := rfl
@[simp] theorem account_height (H : Trace κ) : H.cohortAccount.height=rank H.activity := rfl

theorem account_raw_small :
    Small (fun H:Trace κ=>H.cohortAccount.nonGrowth) (fun H=>H.cohortAccount.work)
      (fun H=>H.cohortAccount.input) := by
  intro b
  obtain ⟨C,estimate⟩ := encounter_raw_small (κ:=κ) b
  refine ⟨C,fun H=>?_⟩
  change b*bill H.rawPairs (nongrowth (rank H.activity)) ≤ H.rawPairs.length+C*(2*H.n)
  rw [H.rawPairs_length]
  exact (estimate H).trans (Nat.add_le_add_left (Nat.mul_le_mul_left C (by omega)) _)

theorem linear_of_defect_covers (B : Nat) (cover : ∀H:Trace κ,H.cohortAccount.TraceCovers B)
    (active : Small (fun H:Trace κ=>H.cohortAccount.activeDescents) (fun H=>H.cohortAccount.work)
      (fun H=>H.cohortAccount.input)) : ∃c,∀H:Trace κ,H.cost≤c*H.n := by
  obtain ⟨c,h⟩ := DefectAccount.linear cohortAccount B cover account_raw_small active
  refine ⟨2*c,fun H=>?_⟩
  have row := h H
  rw [account_work,account_input] at row
  exact row.trans_eq (by ring)

end DequeSplay.Relaxed.Trace
