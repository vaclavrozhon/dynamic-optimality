import Splay.CohortBudgetLinear

/-! Accounting for release rounds with bounded singleton defects. The positive
and negative bill estimates are uniform over a family of traces. The fixed
offset measures the extra productive rounds allowed before ordinary dyadic
decay. All lists retain actual multiplicities. -/
namespace DequeSplay.CohortBudget

structure DefectAccount (offset : Nat) where
  input : Nat
  raw : List (Nat × Nat)
  columns : List (Nat × List Nat)
  releases : List Release
  far : Nat → Nat
  height : Nat → Nat
  power : ∀ p, 2^(height p) ≤ 1+far p
  population : bill releases (fun r => 1+far r.donor) ≤ input
  childMass : bill releases (fun r => r.children.length) ≤ raw.length
  roundCount : ∀ r ∈ releases, r.rounds.length ≤ offset+1+(1+r.children.length).log2
  columnEnds : bill columns (fun c => 1+height c.1) ≤ 2*input
  nonpersistent : raw.length ≤ input + columnMass columns

namespace DefectAccount
variable {offset : Nat}

def work (q : DefectAccount offset) := q.raw.length
def nonGrowth (q : DefectAccount offset) := bill q.raw (nongrowth q.height)
def activeDescents (q : DefectAccount offset) := bill q.releases (Release.descents q.height)
def endpoints (q : DefectAccount offset) := bill q.releases (Release.roundFee q.height)
def failed (q : DefectAccount offset) := columnFailures q.height q.columns
def negative (q : DefectAccount offset) := columnDrops q.height q.columns

structure TraceCovers (q : DefectAccount offset) (B : Nat) : Prop where
  all : ∃ exits : List OwnerStep,
    (steps q.columns).Subperm ((q.releases.flatMap Release.ordinary) ++ exits) ∧
    (exits.map OwnerStep.old).Subperm (exitCopies B q.releases)
  young : ∀ a : Nat, ∃ young rest : List OwnerStep,
    (steps q.columns).Subperm (young++rest) ∧
    (young.map OwnerStep.current).Subperm q.raw ∧
    (young.map OwnerStep.sister).Subperm ((List.replicate (a+offset) q.raw).flatten) ∧
    rest.length ≤ B*(a+offset+2)*q.input+q.work/2^a

theorem endpoint_bound (q : DefectAccount offset) (k : Nat) :
    k*q.endpoints ≤ q.work+((k*(offset+1))*(128*(k*(offset+1))+256)+1)*q.input := by
  let A := k*(offset+1)
  let C := A*(128*A+256)+1
  have per (r : Release) (mem : r∈q.releases) :
      k*Release.roundFee q.height r ≤ r.children.length+C*(1+q.far r.donor) := by
    let l := (1+r.children.length).log2
    have count := q.roundCount r mem
    change r.rounds.length ≤ offset+1+l at count
    have length : 1+r.rounds.length ≤ (offset+1)*(2+l) := by
      nlinarith only [count,Nat.zero_le offset,Nat.zero_le (offset*l)]
    have prod := Nat.mul_le_mul length (Nat.le_add_left (q.height r.donor) 1)
    have fee : k*Release.roundFee q.height r ≤ A*(1+q.height r.donor)*(2+l) := by
      unfold Release.roundFee
      calc
        _ ≤ k*((offset+1)*(2+l)*(1+q.height r.donor)) := Nat.mul_le_mul_left _ prod
        _ = _ := by dsimp [A];ring
    exact fee.trans (round_tariff A (q.far r.donor) r.children.length (q.height r.donor) (q.power _))
  have sum := bill_mono per
  rw [bill_mul,bill_add,bill_mul] at sum
  exact sum.trans (Nat.add_le_add q.childMass (Nat.mul_le_mul_left C q.population))

theorem base (q : DefectAccount offset) : q.work ≤ 3*q.input+q.failed+q.negative := by
  have z := column_mass_bound q.height q.columns
  have p := q.nonpersistent
  have e := q.columnEnds
  unfold work failed negative;omega

variable {I : Type} (A : I→DefectAccount offset) (B : Nat) (cover : ∀i,(A i).TraceCovers B)
include cover

theorem negative_small
    (descent : Small (fun i=>(A i).activeDescents) (fun i=>(A i).work) (fun i=>(A i).input)) :
    Small (fun i=>(A i).negative) (fun i=>(A i).work) (fun i=>(A i).input) := by
  intro k
  obtain ⟨C,small⟩ := descent (2*k)
  let g := 2*k*(B+1)
  let u := g*(offset+1)
  let D := u*(128*u+256)+1
  refine ⟨C+D,fun i=>?_⟩
  let q := A i
  obtain ⟨exits,steps,owners⟩ := (cover i).all
  have bound := all_negative q.height B q.columns q.releases exits steps owners
  change q.negative ≤ (B+1)*q.endpoints+q.activeDescents at bound
  have endFee : g*q.endpoints ≤ q.work+D*q.input := q.endpoint_bound g
  have descentFee : 2*k*q.activeDescents ≤ q.work+C*q.input := small i
  have paid : 2*k*q.negative ≤ 2*q.work+(C+D)*q.input := by
    calc
      _ ≤ 2*k*((B+1)*q.endpoints+q.activeDescents) := Nat.mul_le_mul_left _ bound
      _ = g*q.endpoints+2*k*q.activeDescents := by dsimp [g];ring
      _ ≤ (q.work+D*q.input)+(q.work+C*q.input) := Nat.add_le_add endFee descentFee
      _ = _ := by ring
  change k*q.negative ≤ q.work+(C+D)*q.input
  rw [Nat.mul_assoc] at paid
  omega

theorem failed_small
    (raw : Small (fun i=>(A i).nonGrowth) (fun i=>(A i).work) (fun i=>(A i).input)) :
    Small (fun i=>(A i).failed) (fun i=>(A i).work) (fun i=>(A i).input) := by
  intro k
  let a := 2*k+1
  have big : 2*k ≤ 2^a := by have e := Nat.lt_two_pow_self (n:=a);dsimp [a] at *;omega
  obtain ⟨C,price⟩ := raw (2*k*(a+offset+1))
  let D := 2*k*B*(a+offset+2)
  refine ⟨C+D,fun i=>?_⟩
  let q := A i
  obtain ⟨young,rest,steps,current,sister,late⟩ := (cover i).young a
  have fail := young_failures q.height (a+offset) q.columns q.raw young rest steps current sister
  change q.failed ≤ (a+offset+1)*q.nonGrowth+rest.length at fail
  have first := fail.trans (Nat.add_le_add_left late _)
  have tail : 2*k*(q.work/2^a) ≤ q.work :=
    (Nat.mul_le_mul_right _ big).trans (Nat.mul_div_le _ _)
  have rc : (2*k*(a+offset+1))*q.nonGrowth ≤ q.work+C*q.input := price i
  have paid : 2*k*q.failed ≤ 2*q.work+(C+D)*q.input := by
    calc
      _ ≤ 2*k*((a+offset+1)*q.nonGrowth+(B*(a+offset+2)*q.input+q.work/2^a)) :=
        Nat.mul_le_mul_left _ first
      _ = (2*k*(a+offset+1))*q.nonGrowth+2*k*(q.work/2^a)+D*q.input := by dsimp [D];ring
      _ ≤ (q.work+C*q.input)+q.work+D*q.input := Nat.add_le_add_right (Nat.add_le_add rc tail) _
      _ = _ := by ring
  change k*q.failed ≤ q.work+(C+D)*q.input
  rw [Nat.mul_assoc] at paid
  omega

theorem linear
    (raw : Small (fun i=>(A i).nonGrowth) (fun i=>(A i).work) (fun i=>(A i).input))
    (active : Small (fun i=>(A i).activeDescents) (fun i=>(A i).work) (fun i=>(A i).input)) :
    ∃C:Nat,∀i,(A i).work ≤ C*(A i).input := by
  obtain ⟨C,fa⟩ := failed_small A B cover raw 4
  obtain ⟨D,ne⟩ := negative_small A B cover active 4
  refine ⟨12+C+D,fun i=>?_⟩
  have ba := (A i).base
  have f := fa i
  have n := ne i
  nlinarith only [ba,f,n,Nat.zero_le (A i).work,Nat.zero_le (A i).input,
    Nat.zero_le (C*(A i).input),Nat.zero_le (D*(A i).input)]

end DefectAccount
end DequeSplay.CohortBudget
