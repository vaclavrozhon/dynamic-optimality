import Splay.ActualLagSnapshot
import Splay.SnapshotLinear

/-! Unconditional physical first lag moment, including every real
persistent child and arbitrary legal native refresh/admission history. -/
namespace DequeSplay.Trace

theorem actual_lag_linear (H : Trace) (R : Finset H.Receipt) :
    (∑ e∈R,e.trueLag) ≤ 1600000*(H.cost+H.n) :=
  actual_lag_via_cut H R 800000 (fun u hu => H.cut_cost_le u (Nat.le_of_lt hu))

theorem all_lags_linear (H : Trace) :
    (∑ e : H.Receipt,e.trueLag) ≤ 1600000*(H.cost+H.n) :=
  actual_lag_linear H Finset.univ

theorem many_lagged (H : Trace) (R : Finset H.Receipt) (k : ℕ) :
    k*(R.filter (fun e=>k≤e.trueLag)).card ≤ 1600000*(H.cost+H.n) := by
  classical
  let bad := R.filter (fun e=>k≤e.trueLag)
  have h : k*bad.card ≤ ∑ e∈bad,e.trueLag := by
    calc
      _ = ∑ _e∈bad,k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun e he=>(Finset.mem_filter.mp he).2)
  exact h.trans (actual_lag_linear H bad)

end DequeSplay.Trace
