import Geometry.TraversalPatterns
import Geometry.TraversalSwitchDates

/-! Actual last-opposite dates and the finite alphabet paid by genuine
switch sites. A real date is a row index, independent of initial heights. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

def lastOpp (d : Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | t+1, y => if A.RayHit (!d) t y then some t else lastOpp d t y

theorem lastOpp_none {d : Bool} {t y : Nat} : A.lastOpp d t y = none ↔
    ∀v,v<t→¬A.RayHit (!d) v y := by
  induction t with
  | zero => simp [lastOpp]
  | succ t ih =>
    by_cases h : A.RayHit (!d) t y
    · simp only [lastOpp,ite_eq_left h,reduceCtorEq,false_iff]
      exact fun no=>no t (by omega) h
    · rw [lastOpp, ite_eq_right h, ih]
      constructor
      · intro all v vt
        by_cases e:v=t
        · simpa [e] using h
        · exact all v (by omega)
      · exact fun all v vt=>all v (by omega)

theorem lastOpp_some {d : Bool} {t y f : Nat} : A.lastOpp d t y = some f ↔
    f<t ∧ A.RayHit (!d) f y ∧ ∀v,f<v→v<t→¬A.RayHit (!d) v y := by
  induction t with
  | zero => simp [lastOpp]
  | succ t ih =>
    by_cases h : A.RayHit (!d) t y
    · rw [lastOpp,ite_eq_left h,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega,h,fun v a b => by omega⟩
      · rintro ⟨ft,_,no⟩
        by_cases e:t=f
        · exact e
        · exact False.elim (no t (by omega) (by omega) h)
    · rw [lastOpp,ite_eq_right h,ih]
      constructor
      · rintro ⟨ft,hf,no⟩
        refine ⟨by omega,hf,?_⟩
        intro v fv vt
        by_cases e:v=t
        · simpa [e] using h
        · exact no _ fv (by omega)
      · rintro ⟨ft,hf,no⟩
        exact ⟨by by_cases e:f=t; subst f; exact False.elim (h hf); omega,hf,
          fun v fv vt=>no _ fv (by omega)⟩

theorem computed_run {d : Bool} {t y f : Nat} : A.RunMark d t y f ↔
    A.RayHit d t y ∧ A.lastOpp d t y=some f := by
  rw [A.lastOpp_some]; rfl

/-- Any previously hit site on the same ray before a second initial-tag
target would force an opposite contact at that farther target. -/
theorem initial_previously_hit_unique {d : Bool} {u t x y : Nat}
    (old : A.Hit u x) (ut : u<t)
    (rx : A.RayHit d t x) (ry : A.RayHit d t y)
    (ny : A.lastOpp d t y=none) (coord : rayRank d x<rayRank d y) : False := by
  obtain ⟨g,_,gt,yes⟩:=A.intervening_opposite ut old ry rx.2 coord
  exact (A.lastOpp_none.mp ny) g gt yes

/-- Given any represented generation, its tag has one earliest subsequent
actual contact at this target, the initial switch of the run. -/
theorem run_first_switch {d : Bool} {t y f : Nat} (r : A.RunMark d t y f) :
    ∃u, u≤t ∧ A.Previous f u y ∧ A.RayHit d u y ∧ A.Changed u y := by
  have present : ∃u, f<u ∧ A.Hit u y := ⟨t,r.2.1,r.1.1⟩
  obtain ⟨u,⟨fu,uy⟩,minim⟩:=leastDate present
  have ut : u≤t := by
    by_cases hu:u≤t
    · exact hu
    · exact False.elim (minim t (by omega) ⟨r.2.1,r.1.1⟩)
  have previous : A.Previous f u y := ⟨r.2.2.1.1,uy,fu,fun k fk ku h=>minim k ku ⟨fk,h⟩⟩
  have side : A.RayHit d u y := by
    by_cases eq:u=t
    · simpa [eq] using r.1
    · have un:A.src u≠y := (A.hit_live r.1.1).2 u (by omega)
      have no := r.2.2.2 u fu (by omega)
      refine ⟨uy,?_⟩
      have ns : ¬rayRank (!d) (A.src u) < rayRank (!d) y := fun h=>no ⟨uy,h⟩
      cases d <;> simp [rayRank] at ns ⊢ <;> omega
  have first := r.2.2.1.2
  have second := side.2
  refine ⟨u,ut,previous,side,f,previous,?_⟩
  cases d <;> simp [rayRank] at * <;> omega

def RunUsed (e : Nat×Nat) : Prop := ∃ d t, A.RunMark d t e.1 e.2

def generationTicket (e : Nat×Nat) : Nat×Nat :=
    if present : ∃u,A.Previous e.2 u e.1
    then (Classical.choose present,e.1) else (0,e.1)

theorem generation_ticket_previous {e : Nat×Nat} (used : A.RunUsed e) :
    A.Previous e.2 (A.generationTicket e).1 e.1 ∧
    (A.generationTicket e).2=e.1 ∧ A.generationTicket e∈A.switchSites := by
  obtain ⟨d,t,m⟩:=used
  obtain ⟨u,_,pr,_,ch⟩:=A.run_first_switch m
  have present : ∃v,A.Previous e.2 v e.1 := ⟨u,pr⟩
  have eq := A.previous_next_unique (Classical.choose_spec present) pr
  have id : A.generationTicket e=(u,e.1) := by simp [generationTicket,present,eq]
  rw [id]
  exact ⟨pr,rfl,(A.mem_switchSites _).2 ch⟩

theorem generation_ticket_injective {e g : Nat×Nat} (a : A.RunUsed e) (b : A.RunUsed g)
    (eq : A.generationTicket e=A.generationTicket g) : e=g := by
  obtain ⟨ep,ey,_⟩:=A.generation_ticket_previous a
  obtain ⟨gp,gy,_⟩:=A.generation_ticket_previous b
  have sameY : e.1=g.1 := ey.symm.trans ((congrArg Prod.snd eq).trans gy)
  rw [eq,sameY] at ep
  exact Prod.ext sameY (A.previous_unique ep gp)

/-- Any deduplicated alphabet of used (target,last opposite date) symbols
injects into the actual finite switch census, including under restriction. -/
theorem run_alphabet_le (L : List (Nat×Nat)) (distinct : L.Nodup)
    (used : ∀e,e∈L→A.RunUsed e) : L.length ≤ A.switchSites.length := by
  have nod : (L.map A.generationTicket).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_forall_sublist.mpr
    intro e g small eq
    have sub := small.subset
    have eh : e∈L := sub (by simp)
    have gh : g∈L := sub (by simp)
    exact (List.pairwise_iff_forall_sublist.mp distinct small) (A.generation_ticket_injective (used e eh) (used g gh) eq)
  have sub : L.map A.generationTicket ⊆ A.switchSites := by
    intro p h
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp h
    exact (A.generation_ticket_previous (used e he)).2.2
  simpa using nod.length_le_of_subset sub

/-- Physical symbol rows are ordered first by the oriented target key,
then by tag, so all generations of a single target are consecutive. -/
def symbolBefore (d : Bool) (x y : Nat×Nat) : Prop :=
  rayRank d x.1 < rayRank d y.1 ∨ (x.1=y.1 ∧ x.2<y.2)

theorem no_four_symbols {d : Bool} {a b c e : Nat} {X Y : Nat×Nat}
    (ay : A.RunMark d a Y.1 Y.2) (bx : A.RunMark d b X.1 X.2)
    (cy : A.RunMark d c Y.1 Y.2) (ex : A.RunMark d e X.1 X.2)
    (ab : rayRank d (A.src a)<rayRank d (A.src b))
    (bc : rayRank d (A.src b)<rayRank d (A.src c))
    (ce : rayRank d (A.src c)<rayRank d (A.src e))
    (before : symbolBefore d X Y) : False := by
  rcases before with proper | ⟨keys,tags⟩
  · exact A.generation_no_four ay bx.1 cy ex.1 ab bc ce proper
  · rw [keys] at bx
    have := A.same_target_runs ay bx cy ab bc
    omega

def InitMarked (d : Bool) (p : Nat×Nat) : Prop :=
  A.RayHit d p.1 p.2 ∧ A.lastOpp d p.1 p.2=none

def initialTicket (p : Nat×Nat) : Nat :=
  if ∃u, u<p.1 ∧ A.Hit u p.2 then p.1 else n+p.2

theorem initial_ticket_bound {d : Bool} {p : Nat×Nat} (h : A.InitMarked d p) :
    A.initialTicket p < 2*n := by
  have time:=A.hit_time h.1.1
  have key: p.2<n := (A.hit_live h.1.1).1
  unfold initialTicket; split <;> omega

theorem initial_ticket_inj {d : Bool} {p q : Nat×Nat}
    (h : A.InitMarked d p) (k : A.InitMarked d q)
    (same : A.initialTicket p=A.initialTicket q) : p=q := by
  have pt:=A.hit_time h.1.1
  have qt:=A.hit_time k.1.1
  unfold initialTicket at same
  split at same <;> split at same
  · rename_i oldP oldQ
    obtain ⟨u,up,ux⟩:=oldP
    obtain ⟨v,vq,vy⟩:=oldQ
    have coords : rayRank d p.2=rayRank d q.2 := by
      by_cases less : rayRank d p.2<rayRank d q.2
      · have hx : A.RayHit d q.1 p.2 := same ▸ h.1
        exact False.elim (A.initial_previously_hit_unique ux (by omega) hx k.1 k.2 less)
      · by_cases higher : rayRank d q.2 < rayRank d p.2
        · have hy : A.RayHit d p.1 q.2 := same.symm ▸ k.1
          exact False.elim (A.initial_previously_hit_unique vy (by omega) hy h.1 h.2 higher)
        · omega
    exact Prod.ext same (by cases d <;> simp [rayRank] at coords <;> omega)
  · omega
  · omega
  · rename_i newP newQ
    have key : p.2=q.2 := by omega
    have eq : p.1=q.1 := by
      by_cases lt:p.1<q.1
      · exact False.elim (newQ ⟨_,lt,key ▸ h.1.1⟩)
      · by_cases gt:q.1<p.1
        · exact False.elim (newP ⟨_,gt,key.symm ▸ k.1.1⟩)
        · omega
    exact Prod.ext eq key

theorem initial_sites_le {d : Bool} (L : List (Nat×Nat)) (distinct : L.Nodup)
    (all : ∀p,p∈L→A.InitMarked d p) : L.length≤2*n := by
  have nd : (L.map A.initialTicket).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_forall_sublist.mpr
    intro e g small same
    have eh : e∈L := small.subset (by simp)
    have gh : g∈L := small.subset (by simp)
    exact (List.pairwise_iff_forall_sublist.mp distinct small)
      (A.initial_ticket_inj (all e eh) (all g gh) same)
  have cap : L.map A.initialTicket ⊆ List.range (2*n) := by
    intro w hw
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hw
    exact List.mem_range.mpr (A.initial_ticket_bound (all p hp))
  simpa using nd.length_le_of_subset cap

end
end DequeTraversal.Trace
