import Geometry.TraversalSwitchSponsor
import Geometry.TraversalSponsor

/-! The old-row extrema, two possible sponsor groups on a surviving unary
row, and uniqueness of a sponsor's side across all of these groups. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

def ForkKey (p : Nat) : Prop :=
  ∃r, r<n ∧ A.src r=p ∧ ¬A.MinRow r ∧ ¬A.MaxRow r

def ForkNear (u : Nat) : Prop :=
  ∃p, A.ForkKey p ∧ (p=A.src u ∨ p+1=A.src u ∨ p=A.src u+1)

theorem local_not_fork {u p} (good : ¬A.ForkNear u)
    (close : p=A.src u ∨ p+1=A.src u ∨ p=A.src u+1) : ¬A.ForkKey p :=
  fun h => good ⟨p,h,close⟩

theorem min_of_good {u y} (good : ¬A.ForkNear u) (h : A.Hit u y)
    (uy : A.src u<y) : A.MinRow u := by
  classical
  by_cases yes : A.MinRow u
  · exact yes
  · exact False.elim (good ⟨A.src u,⟨u,A.hit_time h,rfl,yes,fun maximum=>by
      have := maximum y (A.hit_reach h); omega⟩,Or.inl rfl⟩)

theorem max_of_good {u y} (good : ¬A.ForkNear u) (h : A.Hit u y)
    (yu : y<A.src u) : A.MaxRow u := by
  classical
  by_cases yes : A.MaxRow u
  · exact yes
  · exact False.elim (good ⟨A.src u,⟨u,A.hit_time h,rfl,fun minimum=>by
      have := minimum y (A.hit_reach h); omega,yes⟩,Or.inl rfl⟩)

theorem allocation_owner {t u y p} (a : A.Allocation t u y p) (good : ¬A.ForkNear u) :
    (A.src u<y ∧ (A.src u=p ∨ A.src u=p+1) ∧
      ∃v,v<n ∧ A.src v=p ∧ ¬A.MaxRow v) ∨
    (y<A.src u ∧ (A.src u=p ∨ p=A.src u+1) ∧
      ∃v,v<n ∧ A.src v=p ∧ ¬A.MinRow v) := by
  rcases a.sides with ⟨uy,_,adj⟩|⟨yu,_,adj⟩
  · obtain ⟨v,vu,src,child,where_⟩:=A.sponsor_min adj a.prior.2.2.1 a.prior.2.2.2
      a.prior.2.1 uy (A.min_of_good good a.prior.2.1 uy)
    exact Or.inl ⟨uy,where_,v,by have:=A.hit_time a.prior.2.1;omega,src,A.right_not_max child⟩
  · obtain ⟨v,vu,src,child,where_⟩:=A.sponsor_max adj a.prior.2.2.1 a.prior.2.2.2
      a.prior.2.1 yu (A.max_of_good good a.prior.2.1 yu)
    exact Or.inr ⟨yu,where_,v,by have:=A.hit_time a.prior.2.1;omega,src,A.left_not_min child⟩

theorem allocated_side_unique {t u y v r z p} (a : A.Allocation t u y p)
    (vld : ¬A.ForkNear u) (b : A.Allocation v r z p) (vld' : ¬A.ForkNear r) :
    A.side u y=A.side r z := by
  rcases A.allocation_owner a vld with ⟨uy,h1,i,hi,ip,noMax⟩|⟨yu,h1,i,hi,ip,noMin⟩ <;>
    rcases A.allocation_owner b vld' with ⟨rz,h2,j,hj,jp,noMax'⟩|⟨zr,h2,j,hj,jp,noMin'⟩
  · simp [side,show ¬y<A.src u by omega,show ¬z<A.src r by omega]
  · have eq:=A.src_inj i j hi hj (ip.trans jp.symm)
    subst j
    apply False.elim
    apply A.local_not_fork vld _ ⟨i,hi,ip,noMin',noMax⟩
    rcases h1 with eq|eq
    · exact Or.inl eq.symm
    · exact Or.inr (Or.inl eq.symm)
  · have eq:=A.src_inj i j hi hj (ip.trans jp.symm)
    subst j
    apply False.elim
    apply A.local_not_fork vld _ ⟨i,hi,ip,noMin,noMax'⟩
    rcases h1 with eq|eq
    · exact Or.inl eq.symm
    · exact Or.inr (Or.inr eq)
  · simp [side,yu,zr]

theorem two_owners_per_row {u t v y z p q} (a : A.Allocation t u y p)
    (b : A.Allocation v u z q) (vld : ¬A.ForkNear u)
    (band : decide (A.src u=p)=decide (A.src u=q)) : p=q := by
  rcases A.allocation_owner a vld with ⟨uy,h1,_⟩|⟨yu,h1,_⟩ <;>
    rcases A.allocation_owner b vld with ⟨uz,h2,_⟩|⟨zu,h2,_⟩
  · rcases h1 with eq|eq <;> rcases h2 with ex|ex <;> simp_all <;> omega
  · have mn:=A.min_of_good vld a.prior.2.1 uy
    have := mn z (A.hit_reach b.prior.2.1);omega
  · have mn:=A.min_of_good vld b.prior.2.1 uz
    have := mn y (A.hit_reach a.prior.2.1);omega
  · rcases h1 with eq|eq <;> rcases h2 with ex|ex <;> simp_all <;> omega

theorem previous_right_sponsor {t u y z} (a : A.Previous t u y)
    (uy : A.src u<y) (yt : y<A.src t) (hz : A.Hit t z) (zy : z<y) :
    ∃p,A.Allocation t u y p := by
  obtain ⟨i,hi,small⟩:=leastDate (P:=fun j=>j≤y ∧ y-j<y ∧ A.Hit t (y-j))
    ⟨y-z,by omega,by simpa [Nat.sub_sub_self (by omega : z≤y)] using zy,
      by simpa [Nat.sub_sub_self (by omega : z≤y)] using hz⟩
  refine ⟨y-i,a,Or.inl ⟨uy,yt,⟨hi.2.1,Or.inr yt,hi.2.2,a.1,?_⟩⟩⟩
  intro k lk ky hit
  have eq : y-(y-k)=k := by omega
  exact small (y-k) (by omega) ⟨by omega,by omega,by simpa [eq] using hit⟩

theorem previous_left_sponsor {t u y z} (a : A.Previous t u y)
    (yu : y<A.src u) (ty : A.src t<y) (hz : A.Hit t z) (yz : y<z) :
    ∃p,A.Allocation t u y p := by
  obtain ⟨p,hp,small⟩:=leastDate (P:=fun k=>y<k ∧ A.Hit t k) ⟨z,yz,hz⟩
  exact ⟨p,a,Or.inr ⟨yu,ty,⟨hp.1,Or.inl ty,a.1,hp.2,fun k ky kp hit=>small k kp ⟨ky,hit⟩⟩⟩⟩

end
end DequeTraversal.Trace
