import SplayTraversal.FringeSpanTime
import Mathlib.Tactic

/-! Each charged date consumes a permanent resident of its packet. At
    small population one capped token pays that date, and at large
    population a 1/K fraction of visits pays it. No matching density
    or entropy assumptions are needed. -/
namespace SplayLaminar.Packet
open SplayTraversal.Fringe Finset
noncomputable section

theorem one_step (K before after : Nat) (event : Bool) (down : after≤before)
    (paid : event=true → after<before) :
    K*((if event then 1 else 0)+min K after) ≤
        K*min K before + (if event then before else 0) := by
  cases event
  · simpa using Nat.mul_le_mul_left K (min_le_min_left K down)
  · have less:=paid rfl
    simp only [ite_true]
    by_cases large:K≤before
    · rw [min_eq_left large,Nat.mul_add,Nat.mul_one]
      have bounded:=Nat.mul_le_mul_left K (min_le_left K after)
      omega
    · have bottom:after≤K:=by omega
      rw [min_eq_right bottom,min_eq_right (Nat.le_of_not_ge large)]
      exact (Nat.mul_le_mul_left K (by omega : 1+after≤before)).trans (Nat.le_add_right ..)

theorem one (K : Nat) {n : Nat} (pop : Fin (n+1) → Nat) (billed : Fin n → Bool)
    (a b : Fin (n+1)) (ab : a≤b)
    (down : ∀i∈during a b,pop i.succ≤pop i.castSucc)
    (lose : ∀i∈during a b,billed i=true → pop i.succ<pop i.castSucc) :
    K*((during a b).filter fun i => billed i).card ≤ K^2 +
      ∑i∈during a b,if billed i then pop i.castSucc else 0 := by
  let count:=fun i=>K*(if billed i then 1 else 0)
  let charge:=fun i=>if billed i then pop i.castSucc else 0
  let bank:=fun i=>K*min K (pop i)
  have total:=time_telescope count charge bank a b ab (by
    intro i hi
    simpa [count,charge,bank,Nat.mul_add] using
      one_step K (pop i.castSucc) (pop i.succ) (billed i) (down i hi) (lose i hi))
  have cap:bank a≤K^2:=by simpa [bank,pow_two] using Nat.mul_le_mul_left K (min_le_left K (pop a))
  have exactCount : (∑i∈during a b,count i)=K*((during a b).filter fun i => billed i).card := by
    simp only [count,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id]
  rw [exactCount] at total
  change _≤K^2 + ∑i∈during a b,charge i
  omega

/-- All terms are over actual charged rows, so artificial prebirth occupancy
    of a packet costs only its one initialization even when runs are split. -/
theorem many {α : Type*} [DecidableEq α] (A : Finset α) (K : Nat) {n : Nat}
    (pop : α → Fin (n+1) → Nat) (billed : α → Fin n → Bool) (a b : Fin (n+1)) (ab : a≤b)
    (down : ∀p∈A,∀i∈during a b,pop p i.succ≤pop p i.castSucc)
    (lose : ∀p∈A,∀i∈during a b,billed p i=true → pop p i.succ<pop p i.castSucc)
    (q : Fin n → Nat) (disjointVisits : ∀i∈during a b,
      (∑p∈A,if billed p i then pop p i.castSucc else 0) ≤ q i) :
    K*(∑p∈A,((during a b).filter fun i=>billed p i).card) ≤
      K^2*A.card+∑i∈during a b,q i := by
  have raw:=Finset.sum_le_sum (s:=A) (fun p pm=>one K (pop p) (billed p) a b ab (down p pm) (lose p pm))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_comm (s:=A)] at raw
  have budget:=Finset.sum_le_sum disjointVisits
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at raw
  rw [Nat.mul_comm A.card] at raw
  omega

theorem permanent (before after : Finset Nat) (stays : after ⊆ before)
    {y : Nat} (old : y∈before) (leaves : y∉after) : after.card<before.card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨stays,fun same => leaves (same ▸ old)⟩)

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.many
