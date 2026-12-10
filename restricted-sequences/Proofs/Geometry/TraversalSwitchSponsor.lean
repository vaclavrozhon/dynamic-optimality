import Geometry.TraversalSwitchDates
import Geometry.TraversalPatterns
import Geometry.TraversalMirror

/-! Allocation of an actual direction change to its nearest old cohit in
the direction of the incoming source. Old cohit dates uniquely determine
the receiver; consecutive dates in a sponsor group force a real excursion. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

structure Allocation (t u y p : Nat) : Prop where
  prior : A.Previous t u y
  sides :
    (A.src u<y ∧ y<A.src t ∧ A.Adjacent t p y) ∨
    (y<A.src u ∧ A.src t<y ∧ A.Adjacent t y p)

def side (u y : Nat) : Bool := decide (y<A.src u)

theorem Allocation.old_side {t u y p} (h : A.Allocation t u y p) :
    A.Original p t (A.side u y) := by
  rcases h.sides with ⟨uy,yt,adj⟩ | ⟨yu,ty,adj⟩
  · have py:=adj.ordered
    exact ⟨adj.first,by omega,by simp [oldDirection,side,show ¬A.src t<p by omega,show ¬y<A.src u by omega]⟩
  · have yp:=adj.ordered
    exact ⟨adj.last,by omega,by simp [oldDirection,side,show A.src t<p by omega,yu]⟩

theorem Allocation.same_target {t u v p y z} (a : A.Allocation t u y p)
    (b : A.Allocation t v z p) (sign : A.side u y=A.side v z) : y=z := by
  rcases a.sides with ⟨uy,_,ap⟩|⟨yu,_,ap⟩ <;> rcases b.sides with ⟨vz,_,bp⟩|⟨zv,_,bp⟩
  · have py:=ap.ordered; have pz:=bp.ordered
    by_cases yz : y<z
    · exact False.elim (bp.between y py yz ap.last)
    by_cases zy : z<y
    · exact False.elim (ap.between z pz zy bp.last)
    omega
  · simp [side,show ¬y<A.src u by omega,zv] at sign
  · simp [side,yu,show ¬z<A.src v by omega] at sign
  · have yp:=ap.ordered; have zp:=bp.ordered
    by_cases yz : y<z
    · exact False.elim (ap.between z yz zp bp.first)
    by_cases zy : z<y
    · exact False.elim (bp.between y zy yp ap.first)
    omega

theorem Allocation.same_sponsor {t u y p q} (a : A.Allocation t u y p)
    (b : A.Allocation t u y q) : p=q := by
  rcases a.sides with ⟨uy,_,ap⟩|⟨yu,_,ap⟩ <;> rcases b.sides with ⟨uy',_,bp⟩|⟨yu',_,bp⟩
  · have py:=ap.ordered; have qy:=bp.ordered
    by_cases pq : p<q
    · exact False.elim (ap.between q pq qy bp.first)
    by_cases qp : q<p
    · exact False.elim (bp.between p qp py ap.first)
    omega
  · omega
  · omega
  · have yp:=ap.ordered; have yq:=bp.ordered
    by_cases pq : p<q
    · exact False.elim (bp.between p yp pq ap.last)
    by_cases qp : q<p
    · exact False.elim (ap.between q yq qp bp.last)
    omega

theorem prior_height {t u y} (p : A.Previous t u y) : A.before u y=stamp t := by
  rw [A.unhit_constant (show t+1≤u by have := p.2.2.1; omega)
    (fun v tv vu=>p.2.2.2 v (by omega) vu)]
  exact A.stamp_of_hit p.1

theorem allocation_excursion {t v u y z p} (a : A.Allocation t u y p)
    (b : A.Allocation v u z p) (tv : t<v) (sg : A.side u y=A.side u z) :
    A.Excursion p t (A.side u y) := by
  have hy := A.prior_height a.prior
  have hz := A.prior_height b.prior
  have old := Allocation.old_side A a
  have later:=Allocation.old_side A b
  rw [←sg] at later
  refine ⟨old,?_⟩
  rcases a.sides with ⟨uy,yt,ap⟩|⟨yu,ty,ap⟩ <;> rcases b.sides with ⟨uz,zv,bp⟩|⟨zu,vz,bp⟩
  · have yz : y<z := by
      by_cases same : y=z
      · subst z; unfold stamp at *; omega
      by_cases reverse : z<y
      · have strict := A.hit_strict_interior a.prior.2.1 (z:=z) (by omega) (by omega)
        unfold stamp at *; omega
      omega
    have get := A.first_intervening_opposite (d:=false) tv ap.last (y:=p)
      (show A.RayHit false v p from ⟨bp.first,by have := bp.ordered; simp [rayRank];omega⟩)
      (by simp [rayRank];omega) (by have := ap.ordered; simp [rayRank];omega)
    obtain ⟨g,tg,gv,hg,quiet⟩:=get
    have dir : A.src g<p := by simpa [rayRank] using hg.2
    refine ⟨g,v,⟨ap.first,hg.1,tg,quiet⟩,⟨hg.1,by omega,?_⟩,gv,later⟩
    simp [side,oldDirection,dir,show ¬y<A.src u by omega]
  · simp [side,show ¬y<A.src u by omega,zu] at sg
  · simp [side,yu,show ¬z<A.src u by omega] at sg
  · have zy : z<y := by
      by_cases same : y=z
      · subst z; unfold stamp at *; omega
      by_cases reverse : y<z
      · have strict := A.hit_strict_interior a.prior.2.1 (z:=z) (by omega) (by omega)
        unfold stamp at *; omega
      omega
    have get := A.first_intervening_opposite (d:=true) tv ap.first (y:=p)
      (show A.RayHit true v p from ⟨bp.last,by have := bp.ordered; simp [rayRank];omega⟩)
      (by simp [rayRank];omega) (by have := ap.ordered; simp [rayRank];omega)
    obtain ⟨g,tg,gv,hg,quiet⟩:=get
    have dir : p<A.src g := by simpa [rayRank] using hg.2
    refine ⟨g,v,⟨ap.last,hg.1,tg,quiet⟩,⟨hg.1,by omega,?_⟩,gv,later⟩
    simp [side,oldDirection,yu,show ¬A.src g<p by omega]

end
end DequeTraversal.Trace
