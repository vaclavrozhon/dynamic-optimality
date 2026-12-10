import Geometry.TraversalHighSources
import Geometry.TraversalTargetTariff

/-! A dyadic growth bin can use only a small set of genuine query ranks,
even for interior forks. -/
namespace DequeTraversal.Trace
open Classical DequeTraversalCorner
noncomputable section
variable {n : Nat} (A : Trace n)

def highDates (H : List Nat) : List Nat :=
  (List.range n).filter fun t=>decide (A.rightHigh H t ∨ A.leftHigh H t)

def highRanks (H : List Nat) := (A.highDates H).map A.src

theorem high_ranks_bound (H : List Nat) (nd : H.Nodup) (inside : ∀x∈H,x<n) :
    (A.highRanks H).length≤12*H.length := by
  cases H with
  | nil =>
    simp [highRanks,highDates,rightHigh,leftHigh]
  | cons z H =>
    have upper:=A.high_sources (T:=A.highDates (z::H)) nd inside (List.nodup_range.filter _) (by
      intro t ht
      exact of_decide_eq_true (List.mem_filter.mp ht).2)
    simp only [highRanks,List.length_map,List.length_cons] at *
    omega

theorem high_rank_mem {d t y} {H : List Nat} (h : A.RayHit d t y) (yh : y∈H)
    (ph : A.sponsor d t y∈H) : A.src t∈A.highRanks H := by
  apply List.mem_map_of_mem
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr h.1.1,decide_eq_true ?_⟩
  cases d with
  | false => exact Or.inr ⟨y,yh,h.1,by simpa [rayRank] using h.2,ph⟩
  | true => exact Or.inl ⟨y,yh,h.1,by simpa [rayRank] using h.2,ph⟩

/-- A single target-activity scale, allowing p to be a distinct opposing
live record on every one of a true fork's cells. -/
theorem sponsored_target_bin {d : Bool} {raw : List (Nat×Nat)} {H D : List Nat} {K : Nat}
    (nd : raw.Nodup) (hn : H.Nodup) (inside : ∀x∈H,x<n) (sub : D⊆H)
    (ray : ∀e∈raw,A.RayHit d e.1 e.2) (targets : ∀e∈raw,e.2∈D)
    (sponsors : ∀e∈raw,A.sponsor d e.1 e.2∈H)
    (light : ∀e∈raw,(A.switchInto d e.2).length≤K) :
    raw.length≤rectangleCoefficient*((K+1)*(24*H.length))+12*H.length+D.length+A.changeBudget d D := by
  have fee:=A.selected_target_tariff nd ray
    (fun e h=>A.high_rank_mem (ray e h) (sub (targets e h)) (sponsors e h)) targets light
  have src:=A.high_ranks_bound H hn inside
  have rows : 2*(A.highRanks H).length≤24*H.length := by omega
  have v:=Nat.mul_le_mul_left rectangleCoefficient (Nat.mul_le_mul_left (K+1) rows)
  omega

end
end DequeTraversal.Trace
