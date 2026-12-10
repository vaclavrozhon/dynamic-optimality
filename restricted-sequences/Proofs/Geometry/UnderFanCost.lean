import Geometry.UnderFan
import Geometry.NormalizedFanCost

/-! Raw-graph accounting on actual underthreshold scans, including their true
multiplicities. Only the final two survivor hits of each scan are free. -/
namespace DequeUnder.Arm
variable (A:DequeUnder.Arm)

theorem raw_cost_bound (ts:List Nat) (distinct:ts.Nodup) (edges:List (Nat×Nat))
    (cover:∀t∈ts,∀p z,A.raw.AdjAt t p z→(p,z)∈edges) :
    (ts.map fun t=>(A.hits t).length).sum≤edges.length+2*ts.length := by
 apply DequeArm.Arm.count_sorted_pairs A.hits (fun t=>(A.sorted t).filter _) A.raw.AdjAt _ _ ts distinct edges cover
 · intro t p z pz yes yes' gap
   exact ⟨pz,A.mem_hits.mp yes,A.mem_hits.mp yes',fun w pw wz hit=>gap w pw wz (A.mem_hits.mpr hit)⟩
 · intro s t p z e st edge ze he later
   have tp:=(A.raw.live later.2.1).2.2
   have no:=A.raw.sealed edge.2.1 (A.mem_hits.mp he) (A.raw.live edge.2.2.1).1 edge.1 ze t st (Nat.le_of_lt tp)
   exact no.2 tp later.2.2.1

end DequeUnder.Arm
