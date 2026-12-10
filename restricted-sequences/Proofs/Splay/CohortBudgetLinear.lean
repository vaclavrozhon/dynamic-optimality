import Splay.CohortBudgetLedger

/-! The final family-level implication uses uniform constants in every
little-error estimate. It is independent of any ordinal upper bound. -/
namespace DequeSplay.CohortBudget

/-- Arbitrarily small multiples of the actual pairing work, with a uniform
additive linear constant for the whole family of traces. -/
def Small {I : Type} (cost work input : I → Nat) : Prop :=
  ∀ k : Nat, ∃ C : Nat, ∀ i, k*cost i ≤ work i+C*input i

/-- A list certificate extracted from the physical trace. The global analytical
estimates on raw nongrowth and active high-to-low boundaries are separate. -/
structure Account where
  input : Nat
  raw : List (Nat × Nat)
  columns : List (Nat × List Nat)
  releases : List Release
  far : Nat → Nat
  height : Nat → Nat
  power : ∀ p, 2^(height p) ≤ 1+far p
  population : bill releases (fun r => 1+far r.donor) ≤ input
  childMass : bill releases (fun r => r.children.length) ≤ raw.length
  roundCount : ∀ r ∈ releases, r.rounds.length ≤ 1+(1+r.children.length).log2
  columnEnds : bill columns (fun c => 1+height c.1) ≤ 2*input
  nonpersistent : raw.length ≤ input + columnMass columns

def Account.work (q : Account) := q.raw.length
def Account.nonGrowth (q : Account) := bill q.raw (nongrowth q.height)
def Account.activeDescents (q : Account) := bill q.releases (Release.descents q.height)
def Account.endpoints (q : Account) := bill q.releases (Release.roundFee q.height)
def Account.failed (q : Account) := columnFailures q.height q.columns
def Account.negative (q : Account) := columnDrops q.height q.columns

/-- The downstream combinatorial interface for genuine untagging and sister
uses. The two clauses have no asymptotic coefficients that can vary by trace. -/
structure Account.TraceCovers (q : Account) (B : Nat) : Prop where
  all : ∃ exits : List OwnerStep,
    (steps q.columns).Subperm ((q.releases.flatMap Release.ordinary) ++ exits) ∧
    (exits.map OwnerStep.old).Subperm (exitCopies B q.releases)
  young : ∀ a : Nat, ∃ young rest : List OwnerStep,
    (steps q.columns).Subperm (young++rest) ∧
    (young.map OwnerStep.current).Subperm q.raw ∧
    (young.map OwnerStep.sister).Subperm ((List.replicate a q.raw).flatten) ∧
    rest.length ≤ B*(a+2)*q.input+q.work/2^a

theorem Account.endpoint_bound (q : Account) (k : Nat) :
    k*q.endpoints ≤ q.work+(k*(128*k+256)+1)*q.input := by
  let C := k*(128*k+256)+1
  have per (r : Release) (mem : r ∈ q.releases) :
      k*Release.roundFee q.height r ≤ r.children.length+C*(1+q.far r.donor) := by
    have cnt := q.roundCount r mem
    have mul : (1+r.rounds.length)*q.height r.donor ≤
        (1+q.height r.donor)*(2+(1+r.children.length).log2) := by
      calc
        _ ≤ (2+(1+r.children.length).log2)*q.height r.donor := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2+(1+r.children.length).log2)*(1+q.height r.donor) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := Nat.mul_comm _ _
    exact (Nat.mul_le_mul_left _ mul).trans
      (by simpa only [Nat.mul_assoc,C] using round_tariff k (q.far r.donor) r.children.length (q.height r.donor) (q.power _))
  have a := bill_mono per
  rw [bill_mul,bill_add,bill_mul] at a
  have b := Nat.mul_le_mul_left C q.population
  have c := q.childMass
  exact a.trans (Nat.add_le_add c b)

theorem Account.base (q : Account) : q.work ≤ 3*q.input + q.failed + q.negative := by
  have z := column_mass_bound q.height q.columns
  have p := q.nonpersistent
  have e := q.columnEnds
  unfold Account.work Account.failed Account.negative; omega

theorem negative_small {I : Type} (A : I → Account) (B : Nat)
    (valid : ∀ i, (A i).TraceCovers B)
    (boundary : Small (fun i => (A i).activeDescents) (fun i => (A i).work)
      (fun i => (A i).input)) :
    Small (fun i => (A i).negative) (fun i => (A i).work) (fun i => (A i).input) := by
  intro k
  obtain ⟨C,bc⟩ := boundary (2*k)
  let m := 2*k*(B+1)
  let Z := m*(128*m+256)+1
  refine ⟨C+Z,fun i => ?_⟩
  let q := A i
  obtain ⟨exits,cov,paid⟩ := (valid i).all
  have neg := all_negative q.height B q.columns q.releases exits cov paid
  change q.negative ≤ (B+1)*q.endpoints+q.activeDescents at neg
  have n := Nat.mul_le_mul_left (2*k) neg
  have e := q.endpoint_bound m
  change m*q.endpoints ≤ q.work+Z*q.input at e
  have b := bc i
  change 2*k*q.activeDescents ≤ q.work+C*q.input at b
  have step : 2*k*q.negative ≤ 2*q.work+(C+Z)*q.input := by
    calc
      _ ≤ (2*k)*((B+1)*q.endpoints+q.activeDescents) := n
      _ = m*q.endpoints + (2*k)*q.activeDescents := by dsimp [m]; ring
      _ ≤ (q.work+Z*q.input)+(q.work+C*q.input) := Nat.add_le_add e b
      _ = _ := by ring
  change k*q.negative ≤ q.work+(C+Z)*q.input
  rw [Nat.mul_assoc] at step
  omega

theorem failed_small {I : Type} (A : I → Account) (B : Nat)
    (valid : ∀ i, (A i).TraceCovers B)
    (raw : Small (fun i => (A i).nonGrowth) (fun i => (A i).work)
      (fun i => (A i).input)) :
    Small (fun i => (A i).failed) (fun i => (A i).work) (fun i => (A i).input) := by
  intro k
  let a := 2*k+1
  have big : 2*k ≤ 2^a := by have e := Nat.lt_two_pow_self (n:=a); dsimp [a] at *; omega
  obtain ⟨C,rc⟩ := raw (2*k*(a+1))
  refine ⟨C+2*k*B*(a+2), fun i => ?_⟩
  let q := A i
  obtain ⟨y,rest,cover,use,sis,nor⟩ := (valid i).young a
  have fail := young_failures q.height a q.columns q.raw y rest cover use sis
  change q.failed ≤ (a+1)*q.nonGrowth+rest.length at fail
  have tail : 2*k*(q.work/2^a) ≤ q.work := by
    exact (Nat.mul_le_mul_right _ big).trans (Nat.mul_div_le _ _)
  have rawFee := rc i
  change (2*k*(a+1))*q.nonGrowth ≤ q.work+C*q.input at rawFee
  have first : q.failed ≤ (a+1)*q.nonGrowth+(B*(a+2)*q.input+q.work/2^a) := fail.trans
    (Nat.add_le_add_left nor _)
  have step : 2*k*q.failed ≤ 2*q.work+(C+2*k*B*(a+2))*q.input := by
    calc
      _ ≤ (2*k)*((a+1)*q.nonGrowth+(B*(a+2)*q.input+q.work/2^a)) := Nat.mul_le_mul_left _ first
      _ = (2*k*(a+1))*q.nonGrowth + (2*k)*(q.work/2^a) + 2*k*B*(a+2)*q.input := by ring
      _ ≤ (q.work+C*q.input)+q.work+2*k*B*(a+2)*q.input :=
        Nat.add_le_add_right (Nat.add_le_add rawFee tail) _
      _ = _ := by ring
  change k*q.failed ≤ q.work+(C+2*k*B*(a+2))*q.input
  rw [Nat.mul_assoc] at step
  omega

/-- The numerical closure has no imported Splay or Deque conjecture
and preserves an absolute linear constant for an entire trace family. -/
theorem linear_of_trace_covers {I : Type} (A : I → Account) (B : Nat)
    (valid : ∀ i, (A i).TraceCovers B)
    (raw : Small (fun i => (A i).nonGrowth) (fun i => (A i).work)
      (fun i => (A i).input))
    (boundary : Small (fun i => (A i).activeDescents) (fun i => (A i).work)
      (fun i => (A i).input)) :
    ∃ C : Nat, ∀ i, (A i).work ≤ C*(A i).input := by
  obtain ⟨C,f⟩ := failed_small A B valid raw 4
  obtain ⟨D,n⟩ := negative_small A B valid boundary 4
  refine ⟨12+C+D,fun i => ?_⟩
  have base := (A i).base
  have cf := f i
  have cd := n i
  nlinarith only [cf,cd,base,Nat.zero_le (A i).work,Nat.zero_le (A i).input,
    Nat.zero_le (C*(A i).input),Nat.zero_le (D*(A i).input)]

end DequeSplay.CohortBudget
