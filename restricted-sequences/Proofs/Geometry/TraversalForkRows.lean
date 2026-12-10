import Geometry.TraversalSwitchBudget

/-! The exceptional physical rows in the switch budget are charged on at
most three rows per true fork. This form interfaces with a hereditary
bound on any subset of selected query rows. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

def forkDates : List Nat := (List.range n).filter (fun t=>decide (¬A.MinRow t ∧ ¬A.MaxRow t))
def forkNeighborDates : List Nat := (List.range n).filter (fun t=>decide (A.ForkNear t))
def touchedRanks (t : Nat) : List Nat := (List.range n).filter (fun y=>decide (A.Hit t y))
def degreeOfDates (ds : List Nat) : Nat := (ds.map (fun t=>(A.touchedRanks t).length)).sum

theorem forkDates_mem {t : Nat} : t∈A.forkDates ↔ t<n ∧ ¬A.MinRow t ∧ ¬A.MaxRow t := by
  simp [forkDates]

theorem forkNeighborDates_mem {t : Nat} : t∈A.forkNeighborDates ↔ t<n ∧ A.ForkNear t := by
  simp [forkNeighborDates]

theorem touchedRanks_mem {t y} : y∈A.touchedRanks t ↔ A.Hit t y := by
  simp only [touchedRanks,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨(A.hit_live h).1,h⟩⟩

theorem forkNeighborDates_nodup : A.forkNeighborDates.Nodup := List.nodup_range.filter _

theorem forkNeighborDates_bound : A.forkNeighborDates.length≤3*A.forkDates.length := by
  let ranks := A.forkDates.flatMap (fun t=>[A.src t-1,A.src t,A.src t+1])
  have len (xs : List Nat) : (xs.flatMap (fun t=>[A.src t-1,A.src t,A.src t+1])).length=3*xs.length := by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp [List.flatMap_cons,ih];omega
  have sub : A.forkNeighborDates.map A.src⊆ranks := by
    intro p hp
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    obtain ⟨_,z,⟨t,ht,sz,mn,mx⟩,ne⟩:=A.forkNeighborDates_mem.mp hu
    apply List.mem_flatMap.mpr
    refine ⟨t,A.forkDates_mem.mpr ⟨ht,mn,mx⟩,?_⟩
    rcases ne with eq|eq|eq
    · simp [sz,eq]
    · simp [sz,eq.symm]
    · simp [sz,eq]
  have nd : (A.forkNeighborDates.map A.src).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact A.forkNeighborDates_nodup.imp_of_mem (fun {i j} hi hj ne eq=>
      ne (A.src_inj i j (A.forkNeighborDates_mem.mp hi).1 (A.forkNeighborDates_mem.mp hj).1 eq))
  have cap:=nd.length_le_of_subset sub
  simpa [ranks,len] using cap

theorem forkNeighborhoodCells_cost :
    A.forkNeighborhoodCells.length=A.degreeOfDates A.forkNeighborDates := by
  have rep (xs : List Nat) :
      ((xs.flatMap (fun t=>(List.range n).map (fun y=>(t,y)))).filter
        (fun e=>decide (A.ForkNear e.1 ∧ A.Hit e.1 e.2))).length =
      A.degreeOfDates (xs.filter (fun t=>decide (A.ForkNear t))) := by
    have zero (ys : List Nat) : ys.filter (fun _=>false)=[] := by
      induction ys <;> simp_all
    induction xs with
    | nil=>rfl
    | cons x xs ih=>
      by_cases inc : A.ForkNear x
      · simp [degreeOfDates,List.filter_map,Function.comp_def,inc,touchedRanks,List.filter_append,List.flatMap_cons] at ih ⊢
        exact ih
      · simp [degreeOfDates,List.filter_map,Function.comp_def,inc,zero,touchedRanks,List.filter_append,List.flatMap_cons] at ih ⊢
        exact ih
  exact rep _

theorem direction_changes_on_fork_neighbors :
    A.switchSites.length≤8*n+2*A.degreeOfDates A.forkNeighborDates := by
  rw [←A.forkNeighborhoodCells_cost]
  exact A.direction_changes_bound

end
end DequeTraversal.Trace
