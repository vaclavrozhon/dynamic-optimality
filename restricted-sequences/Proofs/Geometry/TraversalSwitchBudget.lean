import Geometry.TraversalSwitchLedger

/-! Two changes at the nonfork sponsor per nonfinal regular change on a
genuine lowered-cutoff unary row. The remaining cells are charged at most
twice to a fork or one of its neighboring ranks, or at most eight times to
a query. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

private def doubled {α : Type} (xs : List α) : List (α × Bool) :=
  xs.flatMap (fun x=>[(x,false),(x,true)])

private theorem mem_doubled {α : Type} {xs : List α} (x : α) (b : Bool) :
    (x,b)∈doubled xs ↔ x∈xs := by
  cases b <;> simp [doubled]

private theorem doubled_length {α : Type} (xs : List α) : (doubled xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [doubled,List.flatMap_cons] at *;omega

private theorem doubled_nodup {α : Type} {xs : List α} (ord : xs.Nodup) : (doubled xs).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _;simp
  · apply List.Pairwise.imp _ ord
    rintro x y ne ⟨v,b⟩ vx ⟨w,c⟩ wy eq
    rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
    cases b <;> simp_all

private theorem injection_count {α β : Type} (xs : List α) (ys : List β) (pay : α→β)
    (unique : xs.Nodup) (valid : ∀x∈xs,pay x∈ys)
    (inj : ∀x∈xs,∀y∈xs,pay x=pay y→x=y) : xs.length≤ys.length := by
  have nd : (xs.map pay).Nodup := by
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      simp only [List.map_cons,List.nodup_cons]
      obtain ⟨head,tail⟩:=List.nodup_cons.mp unique
      refine ⟨?_,ih tail (fun a ha=>valid a (by simp [ha]))
        (fun a ha b hb=>inj a (by simp [ha]) b (by simp [hb]))⟩
      intro hit
      obtain ⟨z,hz,eq⟩:=List.mem_map.mp hit
      exact head ((inj z (by simp [hz]) x (by simp) eq) ▸ hz)
  have sub : xs.map pay⊆ys := by
    intro z hz;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz;exact valid x hx
  simpa using nd.length_le_of_subset sub

def forkNeighborhoodCells : List (Nat×Nat) :=
  ((List.range n).flatMap (fun u=>(List.range n).map (fun y=>(u,y)))).filter
    (fun e=>decide (A.ForkNear e.1 ∧ A.Hit e.1 e.2))

theorem mem_forkNeighborhoodCells {u y} :
    (u,y) ∈ A.forkNeighborhoodCells ↔ A.ForkNear u ∧ A.Hit u y := by
  simp only [forkNeighborhoodCells,List.mem_filter,decide_eq_true_eq,List.mem_flatMap,
    List.mem_map,List.mem_range]
  constructor
  · exact fun h=>h.2
  · intro h
    exact ⟨⟨u,A.hit_time h.2,y,(A.hit_live h.2).1,rfl⟩,h⟩

theorem direction_changes_bound :
    A.switchSites.length ≤ 8*n+2*A.forkNeighborhoodCells.length := by
  let paid := A.switchSites.filter (fun e=>decide (A.Charged e))
  let lost := A.switchSites.filter (fun e=>decide (A.Unowned e))
  let ends := A.switchSites.filter (fun e=>decide (A.Last e))
  have all := A.switchSites_nodup
  have cover : A.switchSites⊆paid++lost++ends++A.forkNeighborhoodCells := by
    intro e hes;rcases e with ⟨u,y⟩
    have ch:=(A.mem_switchSites _).mp hes
    by_cases own : A.HasOwner (u,y)
    · by_cases bad : A.ForkNear u
      · have item:=(A.mem_forkNeighborhoodCells).mpr ⟨bad,(A.past_spec ch).1.2.1⟩
        simp [item]
      · have reg : A.Regular (u,y) := ⟨ch,bad,own⟩
        by_cases pc : A.Charged (u,y)
        · have m : (u,y)∈paid := List.mem_filter.mpr ⟨hes,by simpa using pc⟩
          simp [m]
        · have m : (u,y)∈ends := List.mem_filter.mpr ⟨hes,by simpa using (show A.Last (u,y) from ⟨reg,pc⟩)⟩
          simp [m]
    · have m : (u,y)∈lost := List.mem_filter.mpr ⟨hes,by apply decide_eq_true;exact own⟩
      simp [m]
  have total := all.length_le_of_subset cover
  simp only [List.length_append] at total
  have cash : 2*paid.length≤A.switchSites.length := by
    rw [←doubled_length]
    apply injection_count _ _ A.ticketCode (doubled_nodup (all.filter _))
    · rintro ⟨e,i⟩ mem
      have p:=(List.mem_filter.mp ((mem_doubled e i).mp mem)).2
      exact A.ticket_is_change (of_decide_eq_true p) i
    · rintro ⟨e,i⟩ em ⟨f,j⟩ fm eq
      exact A.ticket_injective (of_decide_eq_true (List.mem_filter.mp ((mem_doubled e i).mp em)).2)
        (of_decide_eq_true (List.mem_filter.mp ((mem_doubled f j).mp fm)).2) eq
  have waste : lost.length≤2*n := by
    have bounds := injection_count lost (doubled (List.range n)) A.extremeCode (all.filter _)
    have bound := bounds (by
      intro e m
      have ch:=(A.mem_switchSites e).mp (List.mem_filter.mp m).1
      exact (mem_doubled _ _).mpr (List.mem_range.mpr (A.hit_time (A.past_spec ch).1.1)))
      (by
        intro e em f fm eq
        obtain ⟨m,p⟩:=List.mem_filter.mp em
        obtain ⟨m',p'⟩:=List.mem_filter.mp fm
        exact A.extreme_injective ((A.mem_switchSites _).mp m) (of_decide_eq_true p)
          ((A.mem_switchSites _).mp m') (of_decide_eq_true p') eq)
    simpa [doubled_length] using bound
  have last : ends.length≤2*n := by
    have bounds := injection_count ends (doubled (List.range n)) A.finalCode (all.filter _)
    have bound := bounds (by
      intro e m
      have ch:=(A.mem_switchSites e).mp (List.mem_filter.mp m).1
      exact (mem_doubled _ _).mpr (List.mem_range.mpr (A.hit_time (A.past_spec ch).1.2.1)))
      (by
        intro e em f fm eq
        exact A.final_injective (of_decide_eq_true (List.mem_filter.mp em).2)
          (of_decide_eq_true (List.mem_filter.mp fm).2) eq)
    simpa [doubled_length] using bound
  omega

end
end DequeTraversal.Trace
