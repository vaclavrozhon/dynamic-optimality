import Splay.SummableSigned
import SplayLaminar.SummableGrowth
import Splay.RelaxedAccountActual

/-! The scalar assembly is uniform in the arity of the individual physical
matching. The physical success inputs occur only for a chosen finite
row family and genuine promotion cut. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Relaxed DequeSplay.CohortBudget
open Relaxed.Trace.Summable SplayAllAge Finset

noncomputable section

/-- An actual occurrence with revenues controlled by the same donor/center
upper height. The two physical windows are supplied to the success estimate
as separate conditions, so no chronology is encoded by this structure. -/
structure DropInputs {κ : ℕ} (H : Relaxed.Trace κ) (X : Type*) where
  seen : Finset X
  right : X→H.Receipt
  center : X→ℕ
  age : X→ℕ
  buffer : X→ℕ
  centerValid : ∀o∈seen,center o < H.n

namespace DropInputs
variable {κ : ℕ} {H : Relaxed.Trace κ} {X : Type*}
def upper (I : DropInputs H X) (o : X) :=
  min (gainHeight H.activity (I.right o).donor) (gainHeight H.activity (I.center o))
def lower (I : DropInputs H X) (o : X) := gainHeight H.activity (I.right o).target
def discount (I : DropInputs H X) := ∑o∈I.seen,(I.upper o-I.lower o)

def Slots (I : DropInputs H X) (C : ℕ) : Prop :=
  ∀G⊆I.seen,∀(A : Finset ℕ) (k K q : ℕ),0<k→0<K→
    (∀o∈G,(I.right o).trueLag<k ∧ I.age o<k ∧ I.buffer o≤q ∧
      H.activity (I.right o).target≤K ∧ (I.right o).donor∈A ∧ I.center o∈A) →
    G.card≤C*(k+1)^3*(q+2)^2*K*A.card

theorem small_discount (A C k : ℕ) :
    ∃D : ℕ,∀κ,∀H : Relaxed.Trace κ,∀{X : Type*},∀I : DropInputs H X,
      I.Slots C →
      (∀o∈I.seen,∀p∈I.seen,I.right o=I.right p → I.age o=I.age p → o=p) →
      (∑o∈I.seen,(1+I.age o))+(∑o∈I.seen,I.buffer o)≤A*(H.cost+H.n+actualMeter H) →
      k*I.discount ≤ H.cost+D*(H.n+actualMeter H) := by
  classical
  let B := 3*A+4000008
  let b := (B+1)*(k+1)
  let price := (32*C*(b^2+1)^14)*(6*polyConst 28)
  let D := 2*b*price+B
  refine ⟨D,?_⟩
  intro κ H X I sites distinct moment
  let upper := I.upper
  let lower := I.lower
  let fee := risk I.right I.age I.buffer
  have pos : 0<b := Nat.mul_pos (by omega) (by omega)
  have high (o : X) (_ : o∈I.seen) : upper o≤H.n+1 :=
    (Nat.min_le_left ..).trans (Relaxed.Trace.ResidentObservation.height_le (H:=H) _)
  have pack := signed_budget (range H.n) H.activity I.seen upper lower fee (H.n+1) b C pos high (by
    intro j g
    let G := accepted I.seen upper lower fee b j g
    let hs := (range H.n).filter (fun v=>j+g≤gainHeight H.activity v)
    let w := b*(g+1)
    have inside (o : X) (e : o∈G) := mem_filter.mp (mem_filter.mp e).1
    apply sites G (fun o e=>(inside o e).1) hs (w^8) (2^j) w
      (Nat.pow_pos (Nat.mul_pos pos (Nat.succ_pos _))) (Nat.two_pow_pos _)
    intro o hit
    obtain ⟨lo,hi,sl⟩:=(inside o hit).2
    obtain ⟨lag,age,gap⟩:=small_risk ((mem_filter.mp hit).2 : fee o<w)
    have low : Nat.log2 (1+H.activity (I.right o).target)<j := lo
    have atmost : 2^((1+H.activity (I.right o).target).log2+1) ≤ 2^j :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have lim := Nat.lt_log2_self (n:=1+H.activity (I.right o).target)
    have ru : upper o≤gainHeight H.activity (I.right o).donor := Nat.min_le_left .. 
    have rc : upper o≤gainHeight H.activity (I.center o) := Nat.min_le_right ..
    exact ⟨lag,age,gap,by omega,mem_filter.mpr ⟨mem_range.mpr (I.right o).valid,by omega⟩,
      mem_filter.mpr ⟨mem_range.mpr (I.centerValid o (inside o hit).1),by omega⟩⟩)
  have costs := risk_budget I.seen I.right I.age I.buffer distinct
  have vol := paid_volume H
  have riskBound : (∑o∈I.seen,fee o)≤B*(H.cost+(H.n+actualMeter H)) := by
    dsimp only [B,fee]
    nlinarith only [costs,Nat.mul_le_mul_left 3 moment,Nat.mul_le_mul_left 2000004 vol,
      Nat.zero_le (∑o∈I.seen,I.buffer o),Nat.zero_le H.n,Nat.zero_le (actualMeter H)]
  have inv := Relaxed.Trace.ResidentObservation.finite_budget H
  have total : b*I.discount≤ (b*price)*(2*H.n)+B*(H.cost+(H.n+actualMeter H)) :=
    pack.trans (Nat.add_le_add (Nat.mul_le_mul_left (b*price) inv) riskBound)
  have loose : b*I.discount ≤ B*H.cost+D*(H.n+actualMeter H) := by
    apply total.trans
    dsimp only [D]
    nlinarith only [Nat.zero_le ((b*price)*actualMeter H)]
  have bump : (B+1)*(k*I.discount) ≤ b*I.discount := by
    dsimp [b]
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  apply Nat.le_of_mul_le_mul_left (c:=B+1) _ (Nat.succ_pos _)
  calc
    _ ≤ _ := bump.trans loose
    _ ≤ _ := by nlinarith only [Nat.zero_le H.cost,Nat.zero_le (B*(D*(H.n+actualMeter H)))]

end DropInputs

/-- Once the weighted column variation and the unit failures are covered,
the actual raw cardinality closes without any arity in the rescaling. -/
theorem total_of_column_bounds {A D : ℕ}
    (fail : ∀q,∀H : Relaxed.Trace q,
      4*columnFailures (rank H.activity) H.ownerColumns≤H.cost+A*(H.n+actualMeter H))
    (neg : ∀q,∀H : Relaxed.Trace q,
      4*columnDrops (rank H.activity) H.ownerColumns≤H.cost+D*(H.n+actualMeter H)) :
    Summable (24+A+D) := by
  intro q H
  have base := H.cohortAccount.base
  rw [H.account_work,H.account_input] at base
  change H.cost≤3*(2*H.n)+columnFailures (rank H.activity) H.ownerColumns+
    columnDrops (rank H.activity) H.ownerColumns at base
  have f:=fail q H
  have d:=neg q H
  nlinarith only [base,f,d,Nat.zero_le (actualMeter H),Nat.zero_le (A*(H.n+actualMeter H)),Nat.zero_le (D*(H.n+actualMeter H))]

#print axioms DropInputs.small_discount
#print axioms total_of_column_bounds
end
end SplayLaminar.ArmWord
