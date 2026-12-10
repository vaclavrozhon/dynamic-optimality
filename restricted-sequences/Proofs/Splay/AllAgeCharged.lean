import Splay.AllAgeVariation

/-! Standardized ledger endpoint for the signed charge over all actual
nonterminal active adjacencies. -/
namespace DequeSplay.Trace.ResidentObservation
open SplayAllAge
noncomputable section
open Classical

def nonterminalPool (H : DequeSplay.Trace) :=
  H.observationPool.filter (fun o=>(H.atTime o.row).roots.getLast?≠some o.right.target)

def signedPool (H : DequeSplay.Trace) : ℕ :=
  ∑ o∈nonterminalPool H,(o.upperHeight-o.lowerHeight)

def windowCoefficient : ℕ := 2*goodCoefficient*(6*polyConst 6)
def momentCoefficient (C : ℕ) : ℕ := (4*C+2)*1600000

theorem signedPool_eq_capped (H : DequeSplay.Trace) :
    signedPool H = ∑ o∈nonterminalPool H,
      (min (height H o.left.donor) (height H o.left.target) -
        min (height H o.left.donor) (height H o.right.target)) := by
  apply Finset.sum_congr rfl
  intro o m
  change min _ _ - height H o.right.target = min _ _ - min _ _
  omega

/-- The exact form consumed by SplayAllAge.active_small. -/
theorem charged_pool_bound (H : DequeSplay.Trace) (b C : ℕ) (bp : 1≤b)
    (subrun : ∀ (Z : Finset (DropSite H)) (e : H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*signedPool H ≤ b*windowCoefficient*(b^2+1)^3*H.n
      + momentCoefficient C*(H.cost+H.n) := by
  have physical := physical_traced_bound (nonterminalPool H) b C bp
    (fun o m=>(Finset.mem_filter.mp m).2) subrun
  unfold signedPool windowCoefficient momentCoefficient
  convert physical using 1
  ring

end
end DequeSplay.Trace.ResidentObservation
