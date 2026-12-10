import SplayLaminar.SparseRetainedWeights
import SplayLaminar.SparseForkNative

/-! The actual physical visit price of a partial word is controlled by
its static initial search footprint and the incidences of its true forks.
Trimming the unused dictionary preserves every retained contact exactly. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset Classical
open SplayLaminar.Preorder.Retained
noncomputable section
variable (E : PartialExecution)

theorem root_dates : dateSet E E.input=univ := by
  exact filter_eq_self.2 (fun i _=>keys_mem.2 (request_in (E.skeleton.row_mem i.isLt)))

theorem root_forks : forksOf E.input=E.forks := (native_forks E.skeleton (Top.self _)).symm

theorem root_sites : sites E E.input (forksOf E.input)=E.contacts E.forks := by
  rw [sites,root_dates,root_forks]
  rfl

theorem units_le_visits : units E E.input≤E.visits := by
  rw [units,root_dates]
  apply sum_le_sum
  intro i _
  exact (List.toFinset_card_le _).trans (List.length_filter_le ..)

theorem partners_le_dates : partners E E.input ≤ 12*E.dates := by
  rw [partners,root_dates]
  calc
    _ ≤ ∑i : Fin E.dates,(Gap.receiverSet E.initial E.word i).card := by
      apply sum_le_sum
      intro i _
      simp_rw [E.fee_at]
      rw [←card_filter]
      exact card_le_card (fun _ h => (mem_filter.1 h).2)
    _ ≤ _ := Gap.total_receipts E.word E.initialBST E.present E.skeleton.avoids231 E.skeleton.word_injective

/-- The raw estimate against the configured dictionary, before pruning. -/
theorem raw_population {C : Nat} (arm : ArmWord.Summable C) :
    E.visits≤(24*(96*C+7))*(E.initial.num_nodes+E.dates+sites E E.input (forksOf E.input)) := by
  let M:=96*C+6
  have atoms:=sum_le_sum (s:=E.palette) (fun c _=>E.atom_total arm c)
  rw [sum_comm,←mul_sum] at atoms
  simp_rw [E.live_partition] at atoms
  have paid:=E.all_budgets
  have foot:=E.support_size
  have spent:=E.partition
  rw [root_sites]
  let N:=E.initial.num_nodes+E.dates+E.contacts E.forks
  have inner: (∑c∈E.palette,E.budget c)≤24*N:=by dsimp [N];omega
  have outer:3*E.support.card+4*E.dates≤4*N:=by dsimp [N];omega
  have estimate:=spent.trans (Nat.add_le_add (atoms.trans (Nat.mul_le_mul_left M inner)) outer)
  calc _ ≤ M*(24*N)+4*N := estimate
       _ ≤ (24*(96*C+7))*N := by unfold M; nlinarith only [Nat.zero_le N]

theorem raw_fork_bill : ∃M:Nat,∀H:PartialExecution,
    H.visits ≤ M*(H.support.card+H.dates+sites H H.input (forksOf H.input)) := by
  obtain ⟨C,arm⟩:=ArmWord.summable
  refine ⟨24*(96*C+7),fun H=>?_⟩
  let keep:=fun y=>decide (y∈H.support)
  have kept (y : Nat) (hy:y∈staticSupport H.initial H.word) : keep y=true:=decide_eq_true hy
  have input (x:Nat) (xm:x∈H.input): x∈prune keep H.initial := by
    obtain ⟨t,tm,eq⟩:=H.skeleton.query_date xm
    let i : Fin H.dates:=⟨t,tm⟩
    have name:H.word i=x:=eq
    exact name ▸ prune_present keep H.word H.initialBST H.present kept i
  let F : PartialExecution:=⟨H.input,prune keep H.initial,H.inputBST,prune_bst keep H.initial H.initialBST,input⟩
  have paths (i:Fin H.dates): F.skeleton.sparseHits F.initial i=H.skeleton.sparseHits H.initial i :=
    prune_path keep H.word H.initialBST H.present kept i
  have equal:H.visits=F.visits:=sum_congr rfl (fun i _=>congrArg List.length (paths i).symm)
  have size:F.initial.num_nodes≤H.support.card:=footprint_size H.word H.initialBST
  have marks (i:Fin H.dates):F.names i=H.names i := by
    ext y
    simp only [names,List.mem_toFinset]
    apply (F.skeleton.componentHits_mem (T:=F.initial) (i:=i) (y:=y)).trans
    apply Iff.trans _ (H.skeleton.componentHits_mem (T:=H.initial) (i:=i) (y:=y)).symm
    exact and_congr (Iff.of_eq (congrArg (fun path : List Nat=>y∈path) (paths i))) Iff.rfl
  have cells:sites F F.input (forksOf F.input)=sites H H.input (forksOf H.input):=by
    unfold sites
    apply sum_congr rfl
    intro i _
    exact congrArg (fun is : Finset Nat => (is.image (color (forksOf H.input))).card) (marks i)
  have bound:=raw_population F arm
  rw [cells,←equal] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right size H.dates) _))

#print axioms raw_fork_bill
#print axioms units_le_visits
#print axioms partners_le_dates
end
end SplayLaminar.Preorder.PartialExecution.Retained
