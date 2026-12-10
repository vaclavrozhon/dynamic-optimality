import Splay.RelaxedSnapshotBatch

/-! From the genuine Splay state machine to the whole-spine one-cut bound.
This application uses no external shallow-twist or projection theorem. -/
namespace DequeSplay.Relaxed.Trace
variable {q : Nat}
open ScalarMatching Finset
noncomputable section

def snapshotProgram (H : Trace q) (u : Nat) (uv : u≤H.n) : Program (H.initialKeys u).length (q+4) where
  field := H.snapshotField u uv
  count t := if t<H.n then (H.cutPairs u t).length else 0
  batch t := by
    split <;> rename_i v
    · exact H.batchAt u uv t v
    · exact Batch.empty _ _ _

private theorem range_sum (f : Nat→Nat) (n : Nat) :
    ((List.range n).map f).sum=∑i∈Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem cut_cost_le (H : Trace q) (u : Nat) (uv : u≤H.n) :
    H.cutCost u≤200000*(q+4)*(H.atTime u).roots.length := by
  have bound := (H.snapshotProgram u uv).linear (by omega) H.n
  unfold Program.cost at bound
  unfold cutCost
  rw [range_sum]
  calc
    _ = ∑i∈Finset.range H.n,(H.snapshotProgram u uv).count i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [snapshotProgram,Finset.mem_range.mp hi]
    _ ≤ _ := bound

end
end DequeSplay.Relaxed.Trace

