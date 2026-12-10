import SplayLaminar.SparseAtom
import SplayLaminar.SparseForkBudget
import SplayLaminar.SparseTraversal
import SplayLaminar.SummableLinear
import SplayTraversal.PruneFootprint

/-! Ordinary Splay on an incomplete query preorder. The diagonal depends
on the actual number of input forks, independently of the physical
dictionary and of the number of passive internal ranks. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayOrdinary BinaryTree SplayTree Finset Classical Solution.Ackermann
noncomputable section
variable (E : PartialExecution)

def sparseExponent (C : Nat) := Nat.clog 2 (64*(96*C+7))

theorem fork_expansion {C : Nat} (arm : ArmWord.Summable C) :
    E.visits≤2^(sparseExponent C)*(E.initial.num_nodes+E.dates+12*E.dates+(E.scene E.forks).account.cost) := by
  let N:=E.initial.num_nodes
  let m:=E.dates
  let S:=E.scene E.forks
  let U:=N+m+12*m+S.account.cost
  let A:=96*C+6
  have atoms:=sum_le_sum (s:=E.palette) (fun c _=>E.atom_total arm c)
  rw [sum_comm,←mul_sum] at atoms
  simp_rw [E.live_partition] at atoms
  have fund:=E.all_budgets
  have span:=E.contacts_le E.forks E.skeleton.true_forks
  have spent:=E.partition
  have population:=E.support_size
  have small : 8*N+7*E.contacts E.forks+23*m≤37*U:=by
    dsimp only [U,N,m,S];omega
  have outside : 3*E.support.card+4*m≤4*U:=by dsimp only [U,N,m,S];omega
  have restrict:=Nat.mul_le_mul_left A (fund.trans small)
  have combined : E.visits≤A*(37*U)+4*U:=
    spent.trans (Nat.add_le_add (atoms.trans restrict) outside)
  have multiplier : A*37+4≤64*(96*C+7):=by dsimp [A];omega
  calc
    E.visits≤A*(37*U)+4*U := combined
    _ = (A*37+4)*U := by ring
    _ ≤ 2^(sparseExponent C)*U := Nat.mul_le_mul_right _ (multiplier.trans (Nat.le_pow_clog (by decide : 1<2) _))

theorem fork_population {C : Nat} (arm : ArmWord.Summable C) :
    E.visits ≤ 2^(sparseExponent C+1)*E.initial.num_nodes+
      2^((2*sparseExponent C+63)*alpha0 (2*E.forks.card+1))*E.dates := by
  by_cases non : 0<E.dates
  · let a:=sparseExponent C
    let x:=2*E.forks.card+1
    let j:=rank x
    let u:=alpha0 x
    let power:=2*(a+BaseExponent 5 j+4)
    have pos:1≤u:=(positive_diagonal x).1
    have index:j+1≤u:=(positive_diagonal x).2
    have grow:2*a≤2*a*u:=by simpa using Nat.mul_le_mul_left (2*a) pos
    have exponent:power+8≤(2*a+63)*u:=by
      dsimp only [power,BaseExponent]
      rw [show (2*a+63)*u=(2*a)*u+63*u from Nat.add_mul ..]
      omega
    have forks:E.forks.card≤E.dates:=E.skeleton.fork_dates
    have count:=E.retained_at E.forks a E.initial.num_nodes (E.fork_expansion arm) j
    change E.visits≤2^(a+1)*E.initial.num_nodes+2^power*
      (E.dates+12*E.dates+(E.forks.card+1)*SplayLaminar.row (rank x) x) at count
    rw [rank_spec] at count
    have bit:E.dates+12*E.dates+(E.forks.card+1)*cutoff≤256*E.dates:=by change _+_*64≤_;omega
    apply count.trans (Nat.add_le_add_left _ _)
    calc
      _ ≤ 2^power*(256*E.dates):=Nat.mul_le_mul_left _ bit
      _ = 2^(power+8)*E.dates:=by rw [pow_add];ring
      _ ≤ _:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exponent)
  · have empty:E.dates=0:=Nat.eq_zero_of_not_pos non
    have noDates : IsEmpty (Fin E.dates):=⟨fun i=>by have:=i.isLt;omega⟩
    simp [visits]

theorem fork_footprint {C : Nat} (arm : ArmWord.Summable C) :
    E.visits ≤ 2^(sparseExponent C+1)*E.support.card+
      2^((2*sparseExponent C+63)*alpha0 (2*E.forks.card+1))*E.dates := by
  let keep:=fun y=>decide (y∈E.support)
  have retained (y : Nat) (h:y∈staticSupport E.initial E.word) : keep y=true:=decide_eq_true h
  have inputs (x : Nat) (xm:x∈E.input) : x∈prune keep E.initial:=by
    obtain ⟨d,dm,eq⟩:=E.skeleton.query_date xm
    let i : Fin E.dates:=⟨d,dm⟩
    have name : E.word i=x:=eq
    exact name ▸ prune_present keep E.word E.initialBST E.present retained i
  let F : PartialExecution:=⟨E.input,prune keep E.initial,E.inputBST,prune_bst keep E.initial E.initialBST,inputs⟩
  have agree : E.visits=F.visits:=by
    apply sum_congr rfl
    intro i _
    exact congrArg List.length (prune_path keep E.word E.initialBST E.present retained i).symm
  have size : F.initial.num_nodes≤E.support.card:=footprint_size E.word E.initialBST
  exact agree ▸ (F.fork_population arm).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)

theorem sparse_fork_rotations : ∃A B : Nat,∀E : PartialExecution,
    splay.sequence_cost E.initial E.word+E.dates ≤ (A*E.support.card+
      2^(B*alpha0 (2*E.forks.card+1))*E.dates : Nat) := by
  obtain ⟨C,arm⟩:=ArmWord.summable
  refine ⟨2^(sparseExponent C+1),2*sparseExponent C+63,fun E=>?_⟩
  rw [E.native_cost]
  exact_mod_cast E.fork_footprint arm

#print axioms sparse_fork_rotations
end
end SplayLaminar.Preorder.PartialExecution
