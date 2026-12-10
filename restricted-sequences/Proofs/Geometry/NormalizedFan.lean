import Geometry.NormalizedArm
import Geometry.RawFan

/-! The raw fan lemmas applied to the time-indexed Greedy stack, with all
local lifetime, parent and record qualifications derived from its replay. -/
namespace DequeArm.Arm
attribute [local instance] Classical.propDecidable

variable (A : DequeArm.Arm)

/-- Immediately after the true death of x the old parent is the first
remaining key. Zero here merely totalizes the empty case. -/
def stackParent (x : Nat) : Nat := (A.keys (x+1)).head?.getD 0

theorem previous_height (x t : Nat) :
    DequeRawFan.lastBefore (A.birth x) (fun s => A.Touch x s) t = A.before x t := by
  induction t with
  | zero => simp [DequeRawFan.lastBefore,A.initial]
  | succ t ih =>
    by_cases hit : A.Touch x t
    · have old := A.fresh (A.touch_live hit)
      rw [DequeRawFan.lastBefore,ite_eq_left hit,ih,Nat.max_eq_right (Nat.le_of_lt old),A.update,ite_eq_left hit]
    · rw [DequeRawFan.lastBefore,ite_eq_right hit,ih,A.update,ite_eq_right hit]

theorem older_parent {x y : Nat} (real : A.birth x<x) (yb : A.birth y<x) (lt : x<y) :
    x<A.stackParent x ∧ A.birth (A.stackParent x)< A.stackParent x ∧
    A.birth (A.stackParent x)<A.birth x ∧ A.stackParent x≤y := by
  have alive : A.Live y (x+1) := ⟨by omega,by omega⟩
  have has := A.inventory.mpr alive
  have died := A.death_near real
  have change := A.edit x
  simp only [died] at change
  cases shape : A.keys (x+1) with
  | nil => simp [shape] at has
  | cons g rest =>
    have p : A.stackParent x=g := by simp [stackParent,shape]
    rw [p]
    have atNext : A.Live g (x+1) := A.inventory.mp (by simp [shape])
    have atDeath : A.Live g x := A.inventory.mp (by simp [change,shape])
    have xg : x<g := atNext.2
    have bornG := A.nesting (x:=x) ⟨real,Nat.le_refl _⟩ atDeath xg
    have ord := A.sorted (x+1)
    rw [shape] at ord has
    obtain eq | mem := List.mem_cons.mp has
    · subst y; exact ⟨xg,by omega,bornG,Nat.le_refl _⟩
    · exact ⟨xg,by omega,bornG,Nat.le_of_lt ((List.pairwise_cons.mp ord).1 y mem)⟩

/-- The local raw-fan hypotheses are consequences of the indexed replay;
no fan, crossing, release, or temporal assumptions are added. -/
noncomputable def raw : DequeRawFan.Arm where
  key x := A.birth x<x
  birth := A.birth
  parent := A.stackParent
  near t := A.op t=.near
  Hit t x := A.Touch x t
  liveHit := fun hit => by
    obtain ⟨born,dead⟩ := A.touch_live hit
    exact ⟨by omega,born,dead⟩
  deathNear := A.death_near
  nearSource := fun yes => by
    have born := (A.near_source yes).1
    exact ⟨born,born⟩
  nested := fun _ bx tx _ byy ty xy => A.nesting ⟨bx,tx⟩ ⟨byy,ty⟩ xy
  older := fun bx _ _ byy xy => A.older_parent bx byy xy
  nearHit := by
    intro t x hn _ bx tx
    constructor
    · intro hit y _ byy ty yx
      rcases hit with nh | ⟨cut,far,_,_,_⟩
      · simpa only [A.previous_height] using nh.2.2 y ⟨byy,ty⟩ yx
      · rw [hn] at far; contradiction
    · intro recLt
      refine Or.inl ⟨hn,⟨bx,tx⟩,?_⟩
      intro y ylive yx
      obtain ⟨byy,ty⟩ := ylive
      have val := recLt y (by omega) byy ty yx
      simpa only [A.previous_height] using val
  farHigher := by
    intro t x y notNear hit _ byy ty xy
    rcases hit with near | ⟨_,_,_,_,far⟩
    · exact False.elim (notNear near.1)
    · simpa only [A.previous_height] using far y ⟨byy,ty⟩ xy

@[simp] theorem raw_alive {x t} : A.raw.Alive t x ↔ A.Live x t := by
  constructor
  · exact fun h => h.2
  · rintro ⟨b,d⟩; exact ⟨by dsimp [raw]; omega,b,d⟩

@[simp] theorem raw_height (x t) : A.raw.Ht t x = A.before x t := A.previous_height x t

@[simp] theorem raw_touch {x t} : A.raw.Hit t x ↔ A.Touch x t := Iff.rfl

/-- The complete exact fan formulation in terms of the true operation's
ordered hit list. Within its extremes, membership is exactly raw adjacency. -/
theorem raw_fan {p c z} (hc : A.raw.Adj p c) (hz : A.raw.Adj p z) :
    c ∈ A.hits (A.stackParent p) ∧ z ∈ A.hits (A.stackParent p) ∧
    ∀ w, c<w → w<z → (w∈ A.hits (A.stackParent p) ↔ A.raw.Adj p w) := by
  obtain ⟨u,ac⟩ := hc; obtain ⟨v,az⟩ := hz
  refine ⟨A.mem_hits.mpr (A.raw.neighbor_record ac).1,A.mem_hits.mpr (A.raw.neighbor_record az).1,?_⟩
  intro w cw wz
  constructor
  · intro hit; exact A.raw.neighbors_between ⟨u,ac⟩ ⟨v,az⟩ cw wz (A.mem_hits.mp hit)
  · rintro ⟨t,aw⟩; exact A.mem_hits.mpr (A.raw.neighbor_record aw).1

/-- Two selected keys that coexist and have parents cannot name the same
release date. The larger lifetime's existence of some proper neighbor is
sufficient to ensure its real parent exists. -/
theorem distinct_parent_live {x y t z} (xl : A.Live x t) (yl : A.Live y t) (xy : x<y)
    (yz : A.raw.Adj y z) : A.stackParent x ≠ A.stackParent y := by
  obtain ⟨s,h⟩ := yz
  have px := (A.raw.parentInfo (A.raw_alive.mpr xl) (A.raw_alive.mpr yl) xy).2.2.2
  have py := (A.raw.parentInfo (A.raw.live h.2.1) (A.raw.live h.2.2.1) h.1).1
  change A.stackParent x≤y at px
  change y<A.stackParent y at py
  omega

end DequeArm.Arm
