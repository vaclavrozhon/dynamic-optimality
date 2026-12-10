import Geometry.PathHistory
import Geometry.GeneralLinear

namespace DequePathSearch

open DequeGeometry

/-- The ordinary Greedy Path Conjecture from any supplied initial
dictionary and its actual historical rectangle marks. -/
theorem linear_path {H : History} {keys : List Int} {n : Nat} {rs : List Bool} {c : Nat}
    (run : HistoryRun H keys n (ranks 0 keys.length rs) c) (legal : rs.length ≤ keys.length) :
    c ≤ dequeCoefficient*keys.length + (dequeCoefficient+2)*rs.length := by
  apply path_linear_of_deletes dequeCoefficient dequeCoefficient _ run legal
  intro xs t ds fr le
  simpa only [deletes_length, Nat.mul_add] using deque_height_cost xs (deletes t ds) fr le

/-- Conjecture 5 asks for a permutation of all n keys. -/
theorem linear_path_permutation {H : History} {keys : List Int} {n : Nat} {rs : List Bool}
    {c : Nat} (run : HistoryRun H keys n (ranks 0 keys.length rs) c)
    (allKeys : rs.length = keys.length) :
    c ≤ (2*dequeCoefficient+2)*keys.length := by
  have h := linear_path run (Nat.le_of_eq allKeys)
  rw [allKeys] at h
  calc
    c ≤ dequeCoefficient*keys.length + (dequeCoefficient+2)*keys.length := h
    _ = (2*dequeCoefficient+2)*keys.length := by
      rw [← Nat.add_mul]
      congr 1

end DequePathSearch
