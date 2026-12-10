import Geometry.TraversalSignedColumns

/-! The two actual rays at a true source draw their active end fees from
the same sampled-source list, with the source-date injection intact. -/
namespace DequeTraversal.Trace
open Classical DequeSignedRows
noncomputable section
variable {n : Nat} (A : Trace n)

def growthHeight (y : Nat) := DequeGrid.Grid.logHeight A.growthWeight y

theorem real_grid_level {j : Nat} (pos : 0<j) :
    raysTotal (A.table A.growthHeight j) positive ≤ raysTotal (A.table A.growthHeight j) negative+
    (total (A.table A.growthHeight j) discarded+total (A.table A.growthHeight j) discarded)+
      total (A.table A.growthHeight j) outwardEndFee := by
  apply grid_level _ _ (A.columns_budget _ pos)
  intro ray mr s ms
  obtain ⟨t,_,rayIn⟩:=List.mem_flatMap.mp mr
  rcases List.mem_cons.mp rayIn with rfl|tail
  · obtain ⟨y,_,rfl⟩:=List.mem_map.mp ms
    apply cutLevel_small
  · obtain rfl:=List.mem_singleton.mp tail
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp ms
    apply cutLevel_small

private theorem high_date_of_cell {t j y : Nat} (site : A.RayCell t y)
    (hi : j≤A.oldWeight A.growthHeight t y) : t∈A.highDates (A.levelSet j) := by
  obtain ⟨v,mv,eq⟩:=List.mem_map.mp (A.active_source site hi)
  have vt:=List.mem_range.mp (List.mem_filter.mp mv).1
  have id:=A.src_inj v t vt (A.hit_time site.1) eq
  exact id ▸ mv

theorem endFee_per_ray (d : Bool) (j t : Nat) :
    outwardEndFee (A.layerRay A.growthHeight j d t) ≤
      if t∈A.highDates (A.levelSet j) then 2 else 0 := by
  unfold outwardEndFee
  split
  next yes =>
    obtain ⟨s,ms,positive⟩:=yes
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ms
    have hi : j≤A.oldWeight A.growthHeight t y := by
      by_cases good : j≤A.oldWeight A.growthHeight t y
      · exact good
      · simp [layerSite,cutLevel,raySite,good] at positive
    simp [A.high_date_of_cell (A.rayCell_spec (A.mem_trueRay.mp hy)).1 hi]
  next no => split <;> decide

theorem endFee_budget (j : Nat) :
    total (A.table A.growthHeight j) outwardEndFee≤48*((A.levelSet j).length:Int) := by
  let dates:=A.highDates (A.levelSet j)
  have tally (ts : List Nat) :
      total (ts.flatMap (fun t=>[A.layerRay A.growthHeight j false t,A.layerRay A.growthHeight j true t])) outwardEndFee
      ≤4*(((ts.filter fun t=>decide (t∈dates)).length):Int) := by
    induction ts with
    | nil => simp [total]
    | cons t ts ih =>
      have l:=A.endFee_per_ray false j t
      have r:=A.endFee_per_ray true j t
      change outwardEndFee (A.layerRay A.growthHeight j false t)+
        (outwardEndFee (A.layerRay A.growthHeight j true t)+
         total (ts.flatMap _) outwardEndFee)≤_
      change _≤(if t∈dates then 2 else 0) at l r
      by_cases m:t∈dates
      · simp [m] at l r
        simp only [List.filter_cons,decide_eq_true m,ite_true,List.length_cons,Int.natCast_succ]
        omega
      · simp [m] at l r
        simp only [List.filter_cons,decide_eq_false m,Bool.false_eq_true,ite_false]
        omega
  have sub : ((List.range n).filter fun t=>decide (t∈dates)).Nodup:=List.nodup_range.filter _
  have cap:=sub.length_le_of_subset (show (List.range n).filter (fun t=>decide (t∈dates))⊆dates by
    intro t mt; exact of_decide_eq_true (List.mem_filter.mp mt).2)
  have high:=A.signed_source_budget j
  simp only [highRanks,List.length_map] at high
  have lim : dates.length≤12*(A.levelSet j).length:=high
  have endB:=tally (List.range n)
  unfold table;omega

end
end DequeTraversal.Trace
