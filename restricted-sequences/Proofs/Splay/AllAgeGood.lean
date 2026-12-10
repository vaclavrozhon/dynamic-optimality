import Splay.AllAgeSuccesses
import Splay.TransferNeighborBills

/-! A concrete all-age group contains only physical observations from one trace.
The actual high-key deaths define its slabs. Its five receipt estimates need no
assumptions about matrix support or fiber multiplicity. -/
namespace DequeSplay.Trace
open SplayAllAge
open DequeHorizontal
variable {H : Trace}

def goodWindowsCoefficient := 6*(5*chunkCoefficient+DequeSoft.coefficient+1)
def goodCoefficient := 10*goodWindowsCoefficient

/-- Partition actual operation dates at the selected high-key deaths. -/
noncomputable def deathSlabs (H : Trace) (A : Finset Nat) := TimeSlabs.ofCuts A.toList H.n

private theorem dates_fit (A : Finset Nat) {t : Nat} (v : t≤H.n) :
    (H.deathSlabs A).index t<A.card+1 := by
  simpa [deathSlabs] using Nat.lt_succ_of_le (TimeSlabs.within A.toList H.n v)

private theorem actual_windows (H : Trace) (A : Finset Nat) (k K : Nat) (hA : A.Nonempty) (hp : 0<K) :
    H.GoodWindows (H.deathSlabs A) A k K K goodWindowsCoefficient := by
  classical
  let J := H.deathSlabs A
  have positive := Finset.card_pos.mpr hA
  have productBound : (K+2)*max A.card (A.card+1)≤(3*K)*(2*A.card) := by
    rw [Nat.max_eq_right (Nat.le_succ _)]
    exact Nat.mul_le_mul (by omega) (by omega)
  let opCost := 5*chunkCoefficient
  let chCost := DequeSoft.coefficient
  have one : A.card≤K*A.card := by simpa using Nat.mul_le_mul_right A.card hp
  constructor
  · intro E high low short
    have raw := ReceiptSites.budget E J A (A.card+1) k K short low high (fun e _ =>
      dates_fit A (le_of_lt (e.tagOnCapture.1.trans (e.before.trans e.valid))))
    change (E.image (receiptSlot J)).card≤(k+1)*(opCost*((K+2)*max A.card (A.card+1))+A.card) at raw
    apply raw.trans
    have scaled := Nat.mul_le_mul_left opCost productBound
    have tariff : opCost*((K+2)*max A.card (A.card+1))+A.card≤goodWindowsCoefficient*K*A.card := by
      change _ ≤ (6*(opCost+chCost+1))*K*A.card
      nlinarith only [scaled,one,Nat.zero_le (chCost*K*A.card),Nat.zero_le (K*A.card)]
    calc
      _ ≤ (k+1)*(goodWindowsCoefficient*K*A.card) := Nat.mul_le_mul_left _ tariff
      _ = _ := by ring
  · intro S hits
    have raw := NeighborSites.budget (H:=H) S A J K (A.card+1) (by
      intro i m
      obtain ⟨e,eq,high,low⟩ := hits i m
      obtain rfl := eq
      exact ⟨high,dates_fit A e.valid.le,e,rfl,rfl,low⟩)
    have scaled := Nat.mul_le_mul_left chCost productBound
    change S.card≤chCost*((K+2)*max A.card (A.card+1)) at raw
    change S.card≤(6*(opCost+chCost+1))*K*A.card
    nlinarith only [raw,scaled,Nat.zero_le (opCost*K*A.card),Nat.zero_le (K*A.card)]

namespace ResidentObservation

/-- Absolute per-group bound for any observed set. `k` tests genuine individual
lag and `K` bounds all far promotions of the low right endpoint. -/
theorem actual_good_bound (G : Finset H.ResidentObservation) (A : Finset Nat) (k K : Nat)
    (pk : 0<k) (pK : 0<K)
    (goods : ∀o∈G,o.Good (H.deathSlabs A) (fun e=>e.trueLag<k))
    (oldHigh : ∀o∈G,o.right.donor∈A) (centerHigh : ∀o∈G,o.left.target∈A)
    (low : ∀o∈G,(H.farTimes o.right.target).length≤K) :
    G.card ≤ goodCoefficient*(k+1)^3*K*A.card := by
  classical
  rcases G.eq_empty_or_nonempty with rfl|occupied
  · simp
  obtain ⟨w,hw⟩ := occupied
  let J := H.deathSlabs A
  have nonempty : A.Nonempty := ⟨w.right.donor,oldHigh w hw⟩
  have group := actual_group G J A k K K goodWindowsCoefficient pk (fun e=>e.trueLag<k)
    (fun e h=>(macro_le_trueLag J e).trans_lt h) (actual_windows H A k K nonempty pK)
    goods oldHigh centerHigh low (by
      intro o ho
      have t := o.right.tagOnCapture.1.trans o.right.before
      have last := TimeSlabs.before_upper_cut A.toList H.n (Finset.mem_toList.mpr (oldHigh o ho)) t
      exact last.le.trans (le_of_eq o.sameDonor.symm))
  exact group.good_bound (by unfold goodWindowsCoefficient; omega) pK

end ResidentObservation
end DequeSplay.Trace
