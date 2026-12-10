import Geometry.ArmSealing
import Geometry.NormalizedFanCost
import Audits.RawCalendar

/-! Concrete finite raw grid extracted from a true two-direction receiving
arm. Actual keys are named by their eventual death times. An arbitrary
numerical prefix may be used: intermediate names of two retained
successive targets automatically lie in that same prefix. -/

namespace DequeArm.Arm
open DequeGrid DequeRawCalendar
attribute [local instance] Classical.propDecidable
variable (A : DequeArm.Arm)

noncomputable def finiteGrid (n : Nat) : Grid := fromRelation n (fun p z=>decide (A.raw.Adj p z))
  (by intro p _ z _ edge; obtain ⟨t,adj⟩ := of_decide_eq_true edge; exact adj.1)
  (by intro p b c z e pb bc cz ze _ pc pe bz
      exact A.raw.exclusion pb bc cz ze (of_decide_eq_true pc) (of_decide_eq_true pe) (of_decide_eq_true bz))
  (by intro p _ c z cz _ pc pz gap
      exact decide_eq_true ⟨A.stackParent p,A.raw.consecutive_release (of_decide_eq_true pc) (of_decide_eq_true pz) cz
        (fun q cq qz h=>gap q cq qz (decide_eq_true h))⟩)

@[simp] theorem grid_n (n : Nat) : (A.finiteGrid n).n=n := rfl

@[simp] theorem grid_row {n p z : Nat} : z∈(A.finiteGrid n).row p ↔ z<n ∧ A.raw.Adj p z := by
  change z∈(List.range n).filter (fun u=>decide (A.raw.Adj p u))↔_
  simp

@[simp] theorem grid_col {n p z : Nat} : p∈(A.finiteGrid n).col z ↔ p<n ∧ A.raw.Adj p z := by
  change p∈(List.range n).filter (fun u=>decide (A.raw.Adj u z))↔_
  simp

/-- Literal chronologically distinct FAR dates of the entire key lifetime. -/
noncomputable def fullFarDates (x : Nat) := (List.range x).filter (fun t=>decide (A.Far x t))

@[simp] theorem mem_fullFarDates {x t : Nat} : t∈A.fullFarDates x↔A.Far x t := by
  simp [fullFarDates,and_iff_right_of_imp (fun h=>(A.far_live h).2)]

private theorem same_parent {p q f : Nat} (same : A.stackParent p=A.stackParent q)
    (bp : A.birth p<f) (fp : f<p) (bq : A.birth q<f) (fq : f<q) : p=q := by
  have exclude {x y : Nat} (lt : x<y) (xLive : A.Live x f) (yLive : A.Live y f)
      (equal : A.stackParent x=A.stackParent y) : False := by
    have link := A.raw.parentInfo (A.raw_alive.mpr xLive) (A.raw_alive.mpr yLive) lt
    have lower : x<A.stackParent x := link.1
    have upper : A.stackParent x≤y := link.2.2.2
    cases seen : A.keys (y+1) with
    | nil => have no : A.stackParent y=0 := by simp [stackParent,seen]
             omega
    | cons k ks =>
      have atNext : A.Live k (y+1) := A.inventory.mp (by simp [seen])
      have d := atNext.2
      have edge : A.stackParent y=k := by simp [stackParent,seen]
      omega
  rcases Nat.lt_trichotomy p q with lt | eq | gt
  · exact False.elim (exclude lt ⟨bp,by omega⟩ ⟨bq,by omega⟩ same)
  · exact eq
  · exact False.elim (exclude gt ⟨bq,by omega⟩ ⟨bp,by omega⟩ same.symm)

/-- A genuine interior target z at r_p has its actual latest FAR inside
the sponsor p's lifetime. The nearer neighbor c forces the lower bound
on the date. The farther neighbor e freezes z before p departs. -/
theorem interior_entry {n p z : Nat} (hz : z∈(A.finiteGrid n).row p) (inside : (A.finiteGrid n).interior p z) :
    ∃v : DequeOscillator.Entry A.calendar, v.row=A.stackParent p ∧ v.key=z ∧
      A.birth p<v.date ∧ v.date<p := by
  obtain ⟨c,e,old,later⟩ := Grid.interior_iff.mp inside
  obtain ⟨cm,cz⟩ := prev_mem old
  obtain ⟨em,ze⟩ := next_mem later
  obtain ⟨u,pc⟩ := (A.grid_row.mp cm).2
  obtain ⟨w,pz⟩ := (A.grid_row.mp hz).2
  obtain ⟨v,pe⟩ := (A.grid_row.mp em).2
  have liveP := A.raw.live pz.2.1
  have liveZ := A.raw.live pz.2.2.1
  have vP := A.raw.live pe.2.1
  have uP := A.raw.live pc.2.1
  have uC := A.raw.live pc.2.2.1
  have info := A.raw.parentInfo uP uC pc.1
  have nr := A.raw.neighbor_record pz
  have nc := A.raw.neighbor_record pc
  have parentEq : A.raw.parent p=A.stackParent p := rfl
  have birthEq : A.raw.birth p=A.birth p := rfl
  have rp := A.death_near info.2.1
  rw [parentEq] at rp
  have zn : z≠A.stackParent p := by have fixed : A.stackParent p≤c := info.2.2.2; omega
  have nZ : A.Near z (A.stackParent p) := by
    rcases nr.1 with good | ⟨cut,far,_,_,_⟩
    · exact good
    · change A.op (A.stackParent p) = .far cut at far
      rw [rp] at far; contradiction
  have cLive : A.Live c (A.stackParent p) := A.touch_live nc.1
  have after := A.intrinsic nZ cLive cz
  have cInit : A.birth p<A.before c (A.stackParent p) := by simpa only [A.raw_height,parentEq,birthEq] using nc.2
  have zv := A.raw.earlierLive liveP liveZ pz.1 vP.2.1 (by have := vP.2.2; have := pz.1; omega)
  have chill : A.before z (A.stackParent p)<v := by
    simpa only [A.raw_height,parentEq] using A.raw.cold_on_release pe zv pz.1 ze
  have d := (A.latest_bounds z (A.stackParent p)).2
  have vtime := vP.2.2
  exact ⟨A.entry nZ zn,rfl,rfl,Nat.lt_trans cInit after,by change A.latestFar z (A.stackParent p)<p; omega⟩

noncomputable def rawCalendar (n : Nat) : DequeRawCalendar.Trace (A.finiteGrid n) where
  cal := A.calendar
  sealing := A.sealing
  dates := A.fullFarDates
  parent := A.stackParent
  farKnown := fun _ _ _ h=>A.mem_fullFarDates.mpr h
  siblings := fun _ _ _ _ _ same bp fp bq fq=>A.same_parent same bp fp bq fq
  delivered := fun _ _ _ hz use=>A.interior_entry hz use

theorem raw_nongrowth (n : Nat) :
    (A.finiteGrid n).mass (Grid.nonGrowth (Grid.logHeight (fun x=>(A.fullFarDates x).length)))≤
      6*n+(2+DequeRawCalendar.Trace.price)*(A.finiteGrid n).heightSum (fun x=>(A.fullFarDates x).length) :=
  (A.rawCalendar n).nongrowth

/-- Every scanned key on a complete N-row arm dies within its horizon.
Hence each adjacent hit on such a row actually belongs to this finite grid. -/
theorem reached_grid {n : Nat} (endOfTrace : ∀x,A.birth x<x→x<n) {t p z : Nat}
    (atRow : A.raw.AdjAt t p z) : (p,z)∈(A.finiteGrid n).rawEdges := by
  have hp := (A.raw.live atRow.2.1).1; have hz := (A.raw.live atRow.2.2.1).1
  exact Grid.raw_mem.mpr ⟨endOfTrace p hp,A.grid_row.mpr ⟨endOfTrace z hz,⟨t,atRow⟩⟩⟩

theorem touches_from_grid (n : Nat) (endOfTrace : ∀x,A.birth x<x→x<n) :
    ((List.range n).map (fun t=>(A.hits t).length)).sum≤(A.finiteGrid n).rawSize+2*n := by
  have volume := A.raw_cost_bound (List.range n) List.nodup_range (A.finiteGrid n).rawEdges
    (fun _ _ _ _ real=>A.reached_grid endOfTrace real)
  simpa [Grid.size_edges] using volume

end DequeArm.Arm
