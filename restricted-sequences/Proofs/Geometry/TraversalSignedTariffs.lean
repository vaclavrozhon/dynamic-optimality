import Geometry.TraversalActivityGrowth
import Geometry.TraversalRawNeighbors

/-! Per-level charges for the old-row negative scores and separated inward
junctions. The source set counts actual pivot ranks, including true forks. -/
namespace DequeTraversal.Trace
open Classical DequeTraversalCorner DequeTraversal.ReturnGraph
open DequeGrid.Grid (logHeight)
noncomputable section
variable {n : Nat} (A : Trace n)

def levelSet (j : Nat) := highAt n A.growthWeight j

@[simp] theorem mem_levelSet {j y : Nat} :
    y∈A.levelSet j ↔ y<n ∧ j≤logHeight A.growthWeight y := by simp [levelSet,highAt]

theorem levelSet_distinct (j : Nat) : (A.levelSet j).Nodup := List.nodup_range.filter _

theorem signed_source_budget (j : Nat) : (A.highRanks (A.levelSet j)).length≤12*(A.levelSet j).length :=
  A.high_ranks_bound _ (A.levelSet_distinct j) (fun _ m=>(A.mem_levelSet.mp m).1)

private theorem small_limit {d : Bool} {y j : Nat} (low : logHeight A.growthWeight y<j) :
    (A.switchInto d y).length≤2^j := by
  have b:=DequeGrid.Grid.less_activity low
  cases d <;> simp [growthWeight] at b ⊢ <;> omega

def levelPrice (n : Nat) (F : Nat→Nat) (j : Nat) :=
  (24*rectangleCoefficient)*((2^j+1)*(highAt n F j).length)

private theorem level_price {j m : Nat} (src : m≤12*(A.levelSet j).length)
    (nonempty : 0<(A.levelSet j).length) :
    rectangleCoefficient*((2^j+2)*max (2*(A.levelSet j).length+2) m)≤levelPrice n A.growthWeight j := by
  let N:=(A.levelSet j).length
  have b : max (2*N+2) m≤12*N := by
    apply Nat.max_le.mpr
    constructor <;> dsimp [N] <;> omega
  have twicePlus (x : Nat) : x+2≤2*(x+1) := by omega
  have scale:=twicePlus (2^j)
  have eq (c a e h n' : Nat) : c*((a*h)*(e*n'))=((a*e)*c)*(h*n') := by ac_rfl
  calc _≤rectangleCoefficient*((2*(2^j+1))*(12*N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul scale b)
       _=((2*12)*rectangleCoefficient)*((2^j+1)*N) := eq _ _ _ _ _
       _=_ := rfl

private theorem high_present {j : Nat} {L : List (Nat×Nat)} (non : L≠[])
    (src : ∀p∈L,A.src p.1∈A.highRanks (A.levelSet j)) : 0<(A.levelSet j).length := by
  cases L with
  | nil => contradiction
  | cons p ps =>
    have mem:=src p (by simp)
    have ht:=List.length_pos_of_mem mem
    have b:=A.signed_source_budget j
    omega

theorem negative_level_bound {d left : Bool} {j : Nat} (L : List (Nat×Nat))
    (nd : L.Nodup) (ray : ∀p∈L,A.RayHit (!d) p.1 p.2)
    (src : ∀p∈L,A.src p.1∈A.highRanks (A.levelSet j))
    (light : ∀p∈L,logHeight A.growthWeight p.2<j)
    (beside : ∀p∈L,A.SampleNeighbor left (A.levelSet j) p) :
    L.length≤levelPrice n A.growthWeight j := by
  by_cases empty : L=[]
  · simp [empty]
  · apply Nat.le_trans (A.raw_neighbor_tariff L _ _ (2^j) nd (A.levelSet_distinct j) ray src
                         (fun p m=>A.small_limit (light p m)) beside)
    exact A.level_price (A.signed_source_budget j) (A.high_present empty src)

theorem junction_level_bound {d : Bool} {j : Nat} (L : List (Nat×Nat))
    (nd : L.Nodup) (ray : ∀p∈L,A.RayHit (!d) p.1 p.2)
    (src : ∀p∈L,A.src p.1∈A.highRanks (A.levelSet j))
    (light : ∀p∈L,logHeight A.growthWeight p.2<j)
    (separate : ∀p∈L,∀q∈L,p.1=q.1→rankPart (A.levelSet j) p.2=rankPart (A.levelSet j) q.2→p.2=q.2) :
    L.length≤levelPrice n A.growthWeight j := by
  by_cases empty : L=[]
  · simp [empty]
  · apply Nat.le_trans (A.separated_raw_tariff L _ _ (2^j) nd (A.levelSet_distinct j) ray src
                         (fun p m=>A.small_limit (light p m)) separate)
    exact A.level_price (A.signed_source_budget j) (A.high_present empty src)

theorem total_level_price (cap : Nat) :
    DequeGrid.total (List.range cap) (fun i=>levelPrice n A.growthWeight (i+1)) ≤
    (24*rectangleCoefficient)*(3*DequeGrid.total (List.range n) A.growthWeight) := by
  unfold levelPrice
  rw [DequeGrid.Grid.times_sum]
  exact Nat.mul_le_mul_left _ (highAt_budget n cap A.growthWeight)
end
end DequeTraversal.Trace
