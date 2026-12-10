import Geometry.TraversalCalendar
import Audits.TraversalPattern

/-! The relaxed oscillator with one extra southeast mark in the physical
rank-by-last-opposite-source matrix. -/
namespace DequeTraversal.Trace
open DequeOscMatrix
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

/-- A literal nonsource hit together with its actual last opposite hit. -/
structure SpatialEntry (d : Bool) where
  near : Nat
  key : Nat
  far : Nat
  mark : A.RunMark d near key far

namespace SpatialEntry
variable {A} {d : Bool}

def row (e : A.SpatialEntry d) : Nat := if d then A.src e.near else n-1-A.src e.near
def col (e : A.SpatialEntry d) : Nat := if d then n-1-A.src e.far else A.src e.far

theorem row_lt {e g : A.SpatialEntry d} : e.row<g.row ↔
    rayRank d (A.src e.near)<rayRank d (A.src g.near) := by
  have b:=A.src_bound e.near (A.hit_time e.mark.1.1)
  have c:=A.src_bound g.near (A.hit_time g.mark.1.1)
  cases d <;> simp [row,rayRank] <;> omega

theorem col_lt {e g : A.SpatialEntry d} : e.col<g.col ↔
    rayRank d (A.src g.far)<rayRank d (A.src e.far) := by
  have b:=A.src_bound e.far (A.hit_time e.mark.2.2.1.1)
  have c:=A.src_bound g.far (A.hit_time g.mark.2.2.1.1)
  cases d <;> simp [col,rayRank] <;> omega

theorem row_le {e g : A.SpatialEntry d} (h : e.row≤g.row) :
    rayRank d (A.src e.near)≤rayRank d (A.src g.near) := by
  have := row_lt (e:=g) (g:=e); omega

theorem col_le {e g : A.SpatialEntry d} (h : e.col≤g.col) :
    rayRank d (A.src g.far)≤rayRank d (A.src e.far) := by
  have := col_lt (e:=g) (g:=e); omega

theorem toward (e : A.SpatialEntry d) : rayRank d (A.src e.near)<rayRank d e.key := e.mark.1.2

theorem back (e : A.SpatialEntry d) : rayRank d e.key<rayRank d (A.src e.far) := by
  have h:=e.mark.2.2.1.2
  cases d <;> simp [rayRank] at h ⊢ <;> omega

end SpatialEntry
open SpatialEntry

abbrev SpatialPattern (d : Bool) := CornerPattern (@SpatialEntry.row n A d) SpatialEntry.col

private theorem spatial_range {d : Bool} (G : A.SpatialPattern d)
    {e : A.SpatialEntry d} (mem : e∈G.sites) :
    rayRank d (A.src G.guard.near)≤rayRank d (A.src e.near) ∧
    rayRank d (A.src e.near)<rayRank d (A.src G.guard.far) ∧
    rayRank d (A.src G.guard.far)≤rayRank d (A.src e.far) := by
  obtain ⟨low,high,far⟩:=G.sites_range mem
  have sc:=row_lt.mp high
  have fc:=col_lt.mp G.cornerCol
  have st:=G.corner.toward
  have sf:=G.corner.back
  exact ⟨row_le low,by omega,col_le far⟩

private theorem spatial_frame {d : Bool} (G : A.SpatialPattern d) {e : A.SpatialEntry d}
    (mem : e∈G.sites) :
    G.guard.far<e.near ∧ rayRank d e.key<rayRank d (A.src G.guard.far) ∧ e.far≤G.guard.far := by
  obtain ⟨lo,hi,far⟩:=A.spatial_range G mem
  have old:=A.live_pivot_after (A.calendar_guard_live G.guard.mark lo hi)
    (show A.src e.near=A.src e.near from rfl)
  have key:=A.calendar_target_below e.mark.1 old hi
  refine ⟨old,key,?_⟩
  by_cases lt : rayRank d (A.src G.guard.far)<rayRank d (A.src e.far)
  · exact Nat.le_of_lt (A.calendar_far_order e.mark.2.2.1 key lt)
  · have eq : A.src G.guard.far=A.src e.far := by
      cases d <;> simp [rayRank] at far lt <;> omega
    have :=A.src_inj _ _ (A.hit_time G.guard.mark.2.2.1.1) (A.hit_time e.mark.2.2.1.1) eq
    omega

private theorem spatial_clock {d : Bool} (G : A.SpatialPattern d) {e g : A.SpatialEntry d}
    (em : e∈G.sites) (gm : g∈G.sites) (lt : e.col<g.col) : e.far<g.far := by
  have key:=(A.spatial_frame G em).2.1
  have bound:=(A.spatial_range G gm).2.2
  exact A.calendar_far_order e.mark.2.2.1 (Int.lt_of_lt_of_le key bound) (col_lt.mp lt)

private theorem spatial_step {d : Bool} (G : A.SpatialPattern d) {e g : A.SpatialEntry d}
    (em : e∈G.sites) (gm : g∈G.sites) (rows : e.row<g.row) (cols : e.col<g.col) :
    rayRank d e.key≤rayRank d (A.src g.near) := by
  have fg:=A.spatial_clock G em gm cols
  have f:=(A.spatial_frame G gm).2.2
  have old:=(A.spatial_frame G em).1
  exact A.calendar_increasing_pair e.mark g.mark (row_lt.mp rows) fg (by omega)

private theorem spatial_outer {d : Bool} (G : A.SpatialPattern d) {l r : A.SpatialEntry d}
    (lm : l∈G.sites) (rm : r∈G.sites) {v : Nat} (old : v≤G.guard.far) :
    rayRank d (A.src v)<rayRank d l.key ∨ rayRank d r.key<rayRank d (A.src v) := by
  have lk:=l.toward
  have lower:=(A.spatial_range G lm).1
  have bound:=(A.spatial_frame G rm).2.1
  by_cases le : rayRank d (A.src v)<rayRank d l.key
  · exact Or.inl le
  · by_cases ge : rayRank d r.key<rayRank d (A.src v)
    · exact Or.inr ge
    · have alive:=A.calendar_guard_live G.guard.mark (x:=A.src v) (by omega) (by omega)
      exact False.elim (alive.2 v (by omega) rfl)

private theorem center_site {d : Bool} (G : A.SpatialPattern d) : G.center∈G.sites := by
  simp [CornerPattern.sites]

private theorem next_site {d : Bool} (G : A.SpatialPattern d) : G.afterCenter∈G.sites := by
  simp [CornerPattern.sites]

private theorem spatial_flanks {d : Bool} (G : A.SpatialPattern d)
    {a : A.SpatialEntry d×A.SpatialEntry d} (ha : a∈G.pairs) :
    rayRank d a.1.key<rayRank d G.center.key ∧ rayRank d G.center.key<rayRank d a.2.key := by
  obtain ⟨am,bm⟩:=G.side_sites ha
  obtain ⟨_,ar,br⟩:=G.sideRows a ha
  obtain ⟨ab,bc⟩:=G.sideColumns a ha
  have early:=A.spatial_step G am (A.center_site G) ar (by omega)
  have cross:=A.spatial_step G (A.center_site G) (A.next_site G) G.centerRows G.capColumns.1
  have later:=row_lt.mp br
  have focal:=G.center.toward; have b:=a.2.toward
  omega

theorem spatial_forces_far {d : Bool} (G : A.SpatialPattern d)
    {a : A.SpatialEntry d×A.SpatialEntry d} (ha : a∈G.pairs) :
    ∃v,a.1.far<v ∧ v≤a.2.far ∧ A.RayHit (!d) v G.center.key := by
  obtain ⟨am,bm⟩:=G.side_sites ha; obtain ⟨lx,xr⟩:=A.spatial_flanks G ha
  obtain ⟨ab,bc⟩:=G.sideColumns a ha
  have pq:=A.spatial_clock G am bm ab; have qf:=A.spatial_clock G bm (A.center_site G) bc
  have old:=(A.spatial_frame G (A.center_site G)).2.2
  exact A.calendar_three_key lx xr pq qf a.1.mark.2.2.1.1 a.2.mark.2.2.1.1
    G.center.mark.2.2.1.1 (fun v _ vf=>A.spatial_outer G am bm (by omega))

theorem spatial_forces_near {d : Bool} (G : A.SpatialPattern d)
    {a b : A.SpatialEntry d×A.SpatialEntry d} (ha : a∈G.pairs) (hb : b∈G.pairs)
    (sep : a.2.col<b.1.col) :
    ∃v,a.2.far<v ∧ v<b.1.far ∧ A.RayHit d v G.center.key := by
  have am:=(G.side_sites ha).2; have bm:=(G.side_sites hb).1
  have lx:=(A.spatial_flanks G hb).1; have xr:=(A.spatial_flanks G ha).2
  have pq:=A.spatial_clock G am bm sep
  have qf:=A.spatial_clock G bm (A.center_site G)
    (Nat.lt_trans (G.sideColumns b hb).1 (G.sideColumns b hb).2)
  have old:=(A.spatial_frame G (A.center_site G)).2.2
  have refl (u v : Nat) : rayRank (!d) u<rayRank (!d) v ↔ rayRank d v<rayRank d u := by
    cases d <;> simp [rayRank]
  obtain ⟨v,pv,vq,h⟩:=A.calendar_three_key ((refl _ _).2 xr) ((refl _ _).2 lx) pq qf
    a.2.mark.2.2.1.1 b.1.mark.2.2.1.1 G.center.mark.2.2.1.1 (fun v _ vf=>by
      rcases A.spatial_outer G bm am (v:=v) (by omega) with h|h
      · exact Or.inr ((refl _ _).2 h)
      · exact Or.inl ((refl _ _).2 h))
  have ray : A.RayHit d v G.center.key := by simpa using h
  refine ⟨v,pv,?_,ray⟩
  have guard:=(A.spatial_frame G (A.center_site G)).2.1
  have below:=(A.spatial_range G bm).2.2
  by_cases eq : v=b.1.far
  · subst v
    have side:=ray.2
    omega
  · omega


/-- True starts of direction-d runs after an opposite contact on one key. -/
def switchInto (d : Bool) (y : Nat) : List Nat :=
  (List.range n).filter (fun t=>decide (A.Changed t y ∧ A.RayHit d t y))

theorem switchInto_mem {d : Bool} {t y : Nat} :
    t∈A.switchInto d y ↔ A.Changed t y ∧ A.RayHit d t y := by
  simp only [switchInto,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨A.hit_time h.2.1,h⟩⟩

theorem next_direction_change {d : Bool} {p y t : Nat}
    (far : A.RayHit (!d) p y) (near : A.RayHit d t y) (pt : p<t) :
    ∃u,u∈A.switchInto d y ∧ p<u ∧ ∀v,p<v→A.RayHit d v y→u≤v := by
  obtain ⟨u,⟨pu,uy⟩,minim⟩:=leastDate (P:=fun v=>p<v ∧ A.RayHit d v y) ⟨t,pt,near⟩
  have minle (v : Nat) (pv : p<v) (vy : A.RayHit d v y) : u≤v := by
    by_cases early : v<u
    · exact False.elim (minim v early ⟨pv,vy⟩)
    · omega
  obtain ⟨b,pb,pr⟩:=A.previous_after pu far.1 uy.1
  have side : rayRank (!d) (A.src b)<rayRank (!d) y := by
    by_cases eq : p=b
    · simpa [←eq] using far.2
    · have bu:=pr.2.2.1
      have ns : A.src b≠y := (A.hit_live uy.1).2 b bu
      have nom : ¬rayRank d (A.src b)<rayRank d y :=
        fun lt=>minim b bu ⟨by omega,pr.1,lt⟩
      cases d <;> simp [rayRank] at nom ⊢ <;> omega
  have changed : A.Changed u y := by
    refine ⟨b,pr,?_⟩
    have dest:=uy.2
    cases d <;> simp [rayRank] at side dest <;> omega
  exact ⟨u,A.switchInto_mem.mpr ⟨changed,uy⟩,pu,minle⟩

/-- Each alternating flank pair forces a *different genuine restart* on
the center recipient. This counts direction runs even when any single
opposite run has arbitrarily many individual contacts. -/
theorem spatial_run_budget {d : Bool} (G : A.SpatialPattern d) :
    G.pairs.length≤(A.switchInto d G.center.key).length := by
  let far (a : A.SpatialEntry d×A.SpatialEntry d) : Nat :=
    if mem : a∈G.pairs then Classical.choose (A.spatial_forces_far G mem) else 0
  have possible (a) (h : a∈G.pairs) : a.1.far<far a ∧ far a≤a.2.far ∧
      A.RayHit (!d) (far a) G.center.key := by
    simpa [far,h] using Classical.choose_spec (A.spatial_forces_far G h)
  have next (a) (h : a∈G.pairs) : ∃u,u∈A.switchInto d G.center.key ∧
      far a<u ∧ ∀v,far a<v→A.RayHit d v G.center.key→u≤v := by
    have f:=possible a h
    have early:=A.spatial_clock G (G.side_sites h).2 (A.center_site G) (G.sideColumns a h).2
    exact A.next_direction_change f.2.2 G.center.mark.1 (by have :=G.center.mark.2.1; omega)
  let ticket (a : A.SpatialEntry d×A.SpatialEntry d) : Nat :=
    if h : a∈G.pairs then Classical.choose (next a h) else 0
  have info (a) (h : a∈G.pairs) : ticket a∈A.switchInto d G.center.key ∧
      far a<ticket a ∧ ∀v,far a<v→A.RayHit d v G.center.key→ticket a≤v := by
    simpa [ticket,h] using Classical.choose_spec (next a h)
  have chain : (G.pairs.map ticket).Pairwise (·<·) := by
    apply List.pairwise_map.mpr
    apply G.separated.imp_of_mem
    intro a b ha hb sep
    obtain ⟨v,qv,vp,vy⟩:=A.spatial_forces_near G ha hb sep
    have e:=possible a ha; have l:=possible b hb
    have early:=(info a ha).2.2 v (by omega) vy
    have later:=(info b hb).2.1
    omega
  have nd : (G.pairs.map ticket).Nodup:=chain.imp Nat.ne_of_lt
  have cap : G.pairs.map ticket⊆A.switchInto d G.center.key := by
    intro v hv
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hv
    exact (info a ha).1
  simpa using nd.length_le_of_subset cap

/-- Applies directly to arbitrary restrictions or disjoint ordered row
and column aggregations: only strict coordinate comparisons must lift
between chosen actual representatives. -/
theorem physical_corner_avoids {d : Bool} {m : DequeMatrix.Matrix} {r c K : Nat}
    (rep : DequeOscMatrix.Mark m r c→A.SpatialEntry d)
    (row : ∀a b,a.row<b.row→(rep a).row<(rep b).row)
    (col : ∀a b,a.col<b.col→(rep a).col<(rep b).col)
    (light : ∀e,(A.switchInto d (rep e).key).length≤K) : AvoidsCorner (K+1) m r c := by
  intro G count
  let phys:=G.transport rep row col
  have budget:=A.spatial_run_budget phys
  have lower : phys.pairs.length=K+1 := by simpa [phys,CornerPattern.transport,Pattern.transport] using count
  have upper : (A.switchInto d phys.center.key).length≤K:=light G.center
  omega

end
end DequeTraversal.Trace
