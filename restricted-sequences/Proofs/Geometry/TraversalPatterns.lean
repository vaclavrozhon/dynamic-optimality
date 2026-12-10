import Geometry.TraversalTrace

/-! Direct alternating-pattern exclusions for the actual independent-cutoff
split execution. Both rays use one statement under reflection of key rank. -/
namespace DequeTraversal

/-- Oriented spatial rank, increasing along the chosen survivor ray. -/
def rayRank (right : Bool) (x : Nat) : Int := if right then x else -(x : Int)

private theorem between_keys {d : Bool} {u x v : Nat}
    (h₁ : rayRank d u < rayRank d x) (h₂ : rayRank d x < rayRank d v) :
    min u v < x ∧ x < max u v := by
  cases d <;> simp [rayRank] at * <;> omega

private theorem opposite_rank (d : Bool) (x y : Nat) :
    rayRank (!d) x < rayRank (!d) y ↔ rayRank d y < rayRank d x := by
  cases d <;> simp [rayRank]

namespace Trace
variable {n : Nat} (A : Trace n)

def RayHit (d : Bool) (t y : Nat) : Prop :=
  A.Hit t y ∧ rayRank d (A.src t) < rayRank d y

/-- Real (noninitial) generation of a rightward or leftward nonsource hit.
The tag is the date of its last contact from the opposite direction. -/
def RunMark (d : Bool) (t y f : Nat) : Prop :=
  A.RayHit d t y ∧ f < t ∧ A.RayHit (!d) f y ∧
    ∀ v, f < v → v < t → ¬A.RayHit (!d) v y

theorem ray_source_chronology {d : Bool} {t u y : Nat} (h : A.Hit t y)
    (lt : rayRank d (A.src t) < rayRank d (A.src u))
    (gt : rayRank d (A.src u) < rayRank d y) : t < u := by
  obtain ⟨lo,hi⟩ := between_keys lt gt
  have alive := A.hit_reach h (A.src u) (by omega) (by omega)
  by_cases e : t = u
  · subst u; omega
  · by_cases bad : u<t
    · exact False.elim (alive.2 u bad rfl)
    · omega

private theorem first_after {b t y : Nat} (lt : b<t) (h : A.Hit t y) :
    ∃ v, b<v ∧ v≤t ∧ A.Hit v y ∧ ∀ u, b<u → u<v → ¬A.Hit u y := by
  classical
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ex : ∃ u, b<u ∧ u<t ∧ A.Hit u y
    · obtain ⟨u,bu,ut,hu⟩ := ex
      obtain ⟨v,bv,vu,hv,minimal⟩ := ih u ut bu hu
      exact ⟨v,bv,by omega,hv,minimal⟩
    · exact ⟨t,lt,Nat.le_refl _,h,fun u bu ut hu => ex ⟨u,bu,ut,hu⟩⟩

private theorem before_first {b v y : Nat} (bv : b<v)
    (skip : ∀ u, b<u → u<v → ¬A.Hit u y) : A.before v y ≤ stamp b := by
  rw [A.unhit_constant (show b+1≤v by omega) (fun u lo hi => skip u (by omega) hi)]
  have upper := A.before_le_stamp (b+1) y
  unfold stamp at *; omega

private theorem outside_if_old {d : Bool} {u t y : Nat} (ut : u<t)
    (later : A.RayHit d t y) :
    rayRank d (A.src u) < rayRank d (A.src t) ∨ rayRank d y < rayRank d (A.src u) := by
  by_cases l : rayRank d (A.src u) < rayRank d (A.src t)
  · exact Or.inl l
  · by_cases r : rayRank d y < rayRank d (A.src u)
    · exact Or.inr r
    · have low : min (A.src t) y ≤ A.src u := by
        cases d <;> simp [rayRank] at * <;> omega
      have high : A.src u ≤ max (A.src t) y := by
        cases d <;> simp [rayRank] at * <;> omega
      exact False.elim ((A.hit_reach later.1 _ low high).2 u ut rfl)

/-- A previously stamped interior key forces a genuine opposite touch
on the target in the open time interval. This is the intrinsic tag law
in the strict interior, including independent lowered source cutoffs. -/
theorem first_intervening_opposite {d : Bool} {b c x y : Nat}
    (bc : b<c) (hx : A.Hit b x) (hy : A.RayHit d c y)
    (cx : rayRank d (A.src c) < rayRank d x) (xy : rayRank d x < rayRank d y) :
    ∃ g, b<g ∧ g<c ∧ A.RayHit (!d) g y ∧ ∀ q, b<q → q<g → ¬A.Hit q y := by
  obtain ⟨v,bv,vc,hv,skip⟩ := A.first_after bc hy.1
  have cold := A.before_first bv skip
  have hot := A.old_stamp hx bv
  have fail (sx : rayRank d (A.src v) < rayRank d x) : False := by
    obtain ⟨lo,hi⟩ := between_keys sx xy
    have := A.hit_strict_interior hv lo hi
    omega
  by_cases eq : v=c
  · subst v; exact False.elim (fail cx)
  · have lt : v<c := by omega
    rcases A.outside_if_old lt hy with near | far
    · exact False.elim (fail (by omega))
    · exact ⟨v,bv,lt,⟨hv,(opposite_rank ..).2 far⟩,skip⟩

theorem intervening_opposite {d : Bool} {b c x y : Nat}
    (bc : b<c) (hx : A.Hit b x) (hy : A.RayHit d c y)
    (cx : rayRank d (A.src c) < rayRank d x) (xy : rayRank d x < rayRank d y) :
    ∃ g, b<g ∧ g<c ∧ A.RayHit (!d) g y := by
  obtain ⟨g,bg,gc,hg,_⟩ := A.first_intervening_opposite bc hx hy cx xy
  exact ⟨g,bg,gc,hg⟩

/-- Graph exclusion: the marks a→y and c→y belonging to one generation
forbid b→x for a<b<c<x<y in oriented physical ranks. -/
theorem generation_gap {d : Bool} {a b c x y f : Nat}
    (ay : A.RunMark d a y f) (bx : A.RayHit d b x) (cy : A.RunMark d c y f)
    (ab : rayRank d (A.src a) < rayRank d (A.src b))
    (bc : rayRank d (A.src b) < rayRank d (A.src c))
    (cx : rayRank d (A.src c) < rayRank d x) (xy : rayRank d x < rayRank d y) :
    False := by
  have abt := A.ray_source_chronology ay.1.1 ab (by omega)
  have bct := A.ray_source_chronology bx.1 bc cx
  obtain ⟨g,bg,gc,hg⟩ := A.intervening_opposite bct bx.1 cy.1 cx xy
  exact cy.2.2.2 g (by have := ay.2.1; omega) gc hg

/-- In the rank-ordered source matrix with symbol rows (target, run),
the oriented alternating 2-by-4 pattern is absent for distinct targets. -/
theorem generation_no_four {d : Bool} {a b c e x y f : Nat}
    (ay : A.RunMark d a y f) (bx : A.RayHit d b x)
    (cy : A.RunMark d c y f) (ex : A.RayHit d e x)
    (ab : rayRank d (A.src a) < rayRank d (A.src b))
    (bc : rayRank d (A.src b) < rayRank d (A.src c))
    (ce : rayRank d (A.src c) < rayRank d (A.src e))
    (xy : rayRank d x < rayRank d y) : False :=
  A.generation_gap ay bx cy ab bc (Int.lt_trans ce ex.2) xy

/-- Interleaving of different generation names at the same physical
target is impossible, independent of the target's other contacts. -/
theorem same_target_runs {d : Bool} {a b c y f g : Nat}
    (ay : A.RunMark d a y f) (by' : A.RunMark d b y g) (cy : A.RunMark d c y f)
    (ab : rayRank d (A.src a) < rayRank d (A.src b))
    (bc : rayRank d (A.src b) < rayRank d (A.src c)) : f=g := by
  have abt := A.ray_source_chronology ay.1.1 ab by'.1.2
  have bct := A.ray_source_chronology by'.1.1 bc cy.1.2
  by_cases p : f<g
  · exact False.elim (cy.2.2.2 g p (by have := by'.2.1; omega) by'.2.2.1)
  · by_cases q : g<f
    · exact False.elim (by'.2.2.2 f q (by have := ay.2.1; omega) ay.2.2.1)
    · omega

/-- The common-interval barrier from two previously co-stamped keys.
The later ray lies outside both old endpoints and retains both alive. -/
theorem two_guards {d : Bool} {a c l y r guard : Nat} (ac : a<c)
    (hl : A.Hit a l) (hr : A.Hit a r)
    (hc : A.Hit c y) (reach : A.RayHit d c guard)
    (gfar : rayRank d r ≤ rayRank d guard)
    (cl : rayRank d (A.src c) < rayRank d l)
    (ly : rayRank d l < rayRank d y) (yr : rayRank d y < rayRank d r) :
    False := by
  obtain ⟨v,av,vc,hv,skip⟩ := A.first_after ac hc
  have cold := A.before_first av skip
  have near (sv : rayRank d (A.src v) < rayRank d l) : False := by
    obtain ⟨lo,hi⟩ := between_keys sv ly
    have := A.hit_strict_interior hv lo hi
    have := A.old_stamp hl av
    omega
  have far (sv : rayRank d r < rayRank d (A.src v)) : False := by
    obtain ⟨lo,hi⟩ := between_keys yr sv
    have bound := A.hit_strict_interior hv (z:=r) (by omega) (by omega)
    have := A.old_stamp hr av
    omega
  by_cases eq : v=c
  · subst v; exact near cl
  · rcases A.outside_if_old (by omega : v<c) reach with hn | hf
    · exact near (by omega)
    · exact far (by omega)

/-- A two-row five-column alternating pattern of unqueried contacts
cannot occur on a fixed ray in any generalized-cutoff execution. -/
theorem sparse_no_five {d : Bool} {t u a b c e f : Nat} (tu : t<u)
    (ua : A.RayHit d u a) (tb : A.Hit t b) (uc : A.Hit u c)
    (te : A.Hit t e) (uf : A.RayHit d u f)
    (ab : rayRank d a < rayRank d b) (bc : rayRank d b < rayRank d c)
    (ce : rayRank d c < rayRank d e) (ef : rayRank d e < rayRank d f) : False := by
  exact A.two_guards tu tb te uc uf (Int.le_of_lt ef) (Int.lt_trans ua.2 ab) bc ce

end Trace
end DequeTraversal
