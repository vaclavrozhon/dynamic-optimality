import Geometry.NormalizedFan
import Geometry.GridSlab

/-! The low physical-key term of the telescope, directly on normalized
stack execution. The release observations of `RawSlab` are constructed
from actual raw records, without any row or FAR witnesses as assumptions. -/
namespace DequeArm.Arm
open DequeRawSlab DequeGrid

variable (A : DequeArm.Arm)

private theorem parent_zero_or_greater (x : Nat) : A.stackParent x=0 ∨ x<A.stackParent x := by
  cases hs : A.keys (x+1) with
  | nil => exact Or.inl (by simp [stackParent,hs])
  | cons a xs =>
    have live : A.Live a (x+1) := A.inventory.mp (by simp [hs])
    have gt : x<a := live.2
    exact Or.inr (by simpa [stackParent,hs] using gt)

private theorem parent_unique {x y t : Nat} (ax : A.Live x t) (ay : A.Live y t) (eq : A.stackParent x=A.stackParent y) : x=y := by
  have separate (p q : Nat) (hp : A.Live p t) (hq : A.Live q t) (lt : p<q) : A.stackParent p≠A.stackParent q := by
    have info:=A.raw.parentInfo (A.raw_alive.mpr hp) (A.raw_alive.mpr hq) lt
    change p<A.stackParent p ∧ _ ∧ _ ∧ A.stackParent p≤q at info
    rcases A.parent_zero_or_greater q with zero|later <;> omega
  rcases Nat.lt_trichotomy x y with lt|same|gt
  · exact False.elim (separate _ _ ax ay lt eq)
  · exact same
  · exact False.elim (separate _ _ ay ax gt eq.symm)

noncomputable def slabGeometry : Geometry A.calendar where
  key := fun x=>A.birth x<x
  parentRow:=A.stackParent
  cohit:=A.raw.AdjAt
  crossing:=fun ac bd ab bc cd=>A.raw.crossing_after ac bd ab bc cd
  liveSiblings:=fun _ _ bx dx byy dy eq=>A.parent_unique ⟨bx,Nat.le_of_lt dx⟩ ⟨byy,Nat.le_of_lt dy⟩ eq
  farOffBirth:=by
    intro x y f key far eq
    rcases far with ⟨cut,op,_⟩
    change f=A.birth y at eq; rw [eq,A.born_push key] at op; contradiction
  farOffDeath:=by
    intro x y f key far eq
    rcases far with ⟨cut,op,_⟩
    change f=y at eq; rw [eq,A.death_near key] at op; contradiction

private theorem touch_near {x t : Nat} (hit : A.Touch x t) (op : A.op t=.near) : A.Near x t := by
  rcases hit with near|⟨cut,hop,_⟩
  · exact near
  · rw [op] at hop; contradiction

/-- The actual temporal witnesses for one raw consecutive elbow. The later
edge is used as a shield, regardless of which direction created it. -/
theorem slab_observations {p c z e : Nat} (ac : A.raw.Adj p c) (az : A.raw.Adj p z)
    (ae : A.raw.Adj p e) (cz : c<z) (ze : z<e)
    (gap : ∀q,c<q→q<z→¬A.raw.Adj p q) (real : z≠A.stackParent c) :
    Nonempty (Observations A.slabGeometry ⟨p,c,z⟩) := by
  obtain ⟨u,pc⟩:=ac; obtain ⟨w,pz⟩:=az; obtain ⟨v,pe⟩:=ae
  have link:=A.raw.consecutive_release ⟨u,pc⟩ ⟨w,pz⟩ cz gap
  have hp:=A.raw.live pc.2.1; have hc:=A.raw.live pc.2.2.1
  have pp:=A.raw.parentInfo hp hc pc.1
  have rc:=A.raw.parentInfo (A.raw.live link.2.1) (A.raw.live link.2.2.1) cz
  have hvl:=A.raw.live pe.2.1
  have zv:=A.raw.earlierLive (A.raw.live pz.2.1) (A.raw.live pz.2.2.1) pz.1 hvl.2.1
    (Nat.le_trans hvl.2.2 (Nat.le_of_lt pz.1))
  have cold:=A.raw.cold_on_release pe zv pz.1 ze
  have ez:=(A.raw.neighbor_record pe).1
  have lastZ:=(A.raw.neighbor_record link).1
  have nearP:=A.touch_near (A.raw_touch.mp link.2.2.1) (A.death_near pp.2.1)
  have nearC:=A.touch_near (A.raw_touch.mp lastZ) (A.death_near rc.2.1)
  have parentEarlier : A.stackParent p<z := Nat.lt_of_le_of_lt pp.2.2.2 cz
  let lp:=A.entry nearP (Nat.ne_of_gt parentEarlier)
  let lc:=A.entry nearC real
  refine ⟨{
    left:=lp
    right:=lc
    rowP:=rfl
    rowC:=rfl
    keyP:=rfl
    keyC:=rfl
    nextRow:=Nat.lt_of_le_of_lt pp.2.2.2 rc.1
    ownRow:=?_
    noIntervening:=?_
    oldCohit:=u
    laterCohit:=v
    oldEdge:=pc
    nearBirth:=hp.2.1
    middleBirth:=hc.2.1
    oldContact:=A.raw_touch.mp pc.2.2.1
    oldBefore:=Nat.lt_of_le_of_lt hp.2.2 pp.1
    oldAtDeath:=fun _=>A.stamped (A.raw_touch.mp pc.2.2.1) (Nat.lt_of_le_of_lt hp.2.2 pp.1)
    midLive:=pp.2.2.2
    midNear:=cz
    cold:=?_
    stillNear:=hvl.2.2 }⟩
  · change ¬A.Far z (A.stackParent p); rintro ⟨cut,op,_⟩; rw [show A.op (A.stackParent p)=.near from nearP.1] at op; contradiction
  · intro t gt lt
    exact (A.raw.protected_interval link.2.1 ez (A.raw.live link.2.2.1) cz ze t gt (Nat.le_of_lt lt)).2 lt
  · change A.before z (A.stackParent p)<v
    exact (A.raw_height z (A.stackParent p)) ▸ cold

/-- Instantiate the abstract grid receipt with actual normalized arm
admissions, deaths, and raw touch adjacency. The input contains only an
index range and the incidence definition of the particular table. -/
noncomputable def slabInput (grid : Grid) (rawRow : ∀p<grid.n,∀z<grid.n,
    z∈grid.row p ↔ A.raw.Adj p z) (dates : Nat→List Nat)
    (exactFar : ∀x t, t∈dates x ↔ A.Far x t) : GridInput A.calendar A.slabGeometry grid where
  dates:=dates
  cover:=fun x t far=>(exactFar x t).mpr far
  deathKey:=fun _=>rfl
  realFar:=by
    intro x pos
    cases hs:dates x with
    | nil => simp [hs] at pos
    | cons f fs =>
      have far:=(exactFar x f).mp (by simp [hs]); have live:=A.far_live far
      exact Nat.lt_trans live.1 live.2
  observations:=by
    intro p c z e hp hz previous following real
    obtain ⟨hc,cz⟩:=prev_mem previous
    obtain ⟨he,ze⟩:=next_mem following
    have bound:=grid.rowBound p hp
    have ac:=(rawRow p hp c (bound _ hc)).mp hc
    have az:=(rawRow p hp z (bound _ hz)).mp hz
    have ae:=(rawRow p hp e (bound _ he)).mp he
    apply A.slab_observations ac az ae cz ze _ real
    intro q cq qz adj
    exact prev_gap (grid.rowsOrdered p hp) previous ((rawRow p hp q (Nat.lt_trans qz (bound _ hz))).mpr adj) cq qz

/-- No local chronological, FAR, sealing, noncrossing, or packing
hypothesis remains in this theorem on a normalized arm. -/
theorem slabTurns (grid : Grid) (rawRow : ∀p<grid.n,∀z<grid.n,
    z∈grid.row p ↔ A.raw.Adj p z) (dates : Nat→List Nat)
    (exactFar : ∀x t, t∈dates x ↔ A.Far x t) (t : Nat) (pos : 0<t) :
    (grid.turnSites (Grid.logHeight (fun x=>(dates x).length)) t).length ≤
    (1+6*Input.squareConstant)*((2^t+1)*(grid.highKeys (Grid.logHeight (fun x=>(dates x).length)) t).length) :=
  (A.slabInput grid rawRow dates exactFar).turns t pos

end DequeArm.Arm
