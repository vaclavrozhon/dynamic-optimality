import Geometry.GreedyStaticFootprint

/-! Erase keys outside the finite requested support. Every discarded blocker
has an equally strong kept strict record closer to the source. -/
namespace DequeGeometry.GreedyStatic
noncomputable section
open Classical

private def dist (x y : Int) := (max x y-min x y).toNat

private theorem closer {x y z : Int} (inside : Between x y z) (ne : z≠y) : dist x z<dist x y := by
  unfold Between at inside
  unfold dist
  by_cases xy : x≤y
  · have xz : x≤z:=by omega
    simp [Int.max_eq_right xy,Int.min_eq_left xy,Int.max_eq_right xz,Int.min_eq_left xz]; omega
  · have yx : y≤x:=by omega
    have zx : z≤x:=by omega
    simp [Int.max_eq_left yx,Int.min_eq_right yx,Int.max_eq_left zx,Int.min_eq_right zx]; omega

theorem prefix_witness (D : Keys) (h : Profile) (x y : Int) (mem : D y) :
    ∃z, Mark D h x z ∧ Between x y z ∧ h y≤h z := by
  generalize eq : dist x y = n
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    by_cases hit : Mark D h x y
    · exact ⟨y,hit,between_right ..,Int.le_refl _⟩
    · have witness : ∃z,D z ∧ Between x y z ∧ z≠y ∧ h y≤h z := by
        apply Classical.byContradiction
        intro none
        apply hit
        refine ⟨mem,fun z zm loc ne=>?_⟩
        apply Int.lt_of_not_ge
        intro hz
        exact none ⟨z,zm,loc,ne,hz⟩
      obtain ⟨z,zm,loc,ne,high⟩:=witness
      obtain ⟨u,um,uLoc,above⟩:=ih (dist x z) (eq ▸ closer loc ne) z zm rfl
      refine ⟨u,um,?_,Int.le_trans high above⟩
      unfold Between at *;omega

theorem contract_mark {D K : Keys} {a b : Profile} {x y : Int}
    (sub : ∀z,K z→D z) (same : ∀z,K z→a z=b z) (all : ∀z,Mark D a x z→K z)
    (retained : K y) : Mark D a x y ↔ Mark K b x y := by
  constructor
  · intro m
    refine ⟨retained,fun z zm loc ne=>?_⟩
    rw [←same z zm,←same y retained]; exact m.2 _ (sub _ zm) loc ne
  · intro k
    refine ⟨sub _ retained,fun z zm loc ne=>?_⟩
    obtain ⟨c,hit,left,high⟩:=prefix_witness D a x z zm
    have keep:=all c hit
    have within : Between x y c:=by unfold Between at *;omega
    have neq : c≠y:=by unfold Between at *;omega
    have low:=k.2 c keep within neq
    rw [←same c keep,←same y retained] at low
    omega

theorem exact_contraction {D K : Keys} {h h' : Profile} {s : Int} {w : Nat→Int} {n : Nat}
    (fresh : ∀z,D z→h z≤s) (sub : ∀z,K z→D z) (same : ∀z,K z→h z=h' z)
    (support : ∀i,i<n→∀z,Mark D h (w i) z→K z) (t : Nat) (early : t≤n) :
    (∀z,K z→heights D h s w t z=heights K h' s w t z) ∧
    (t<n→∀z,Mark D (heights D h s w t) (w t) z ↔ Mark K (heights K h' s w t) (w t) z) := by
  have localRow (j : Nat) (time : j<n)
      (state : ∀z,K z→heights D h s w j z=heights K h' s w j z) (z : Int) :
      Mark D (heights D h s w j) (w j) z ↔ Mark K (heights K h' s w j) (w j) z := by
    have all (y : Int) (m : Mark D (heights D h s w j) (w j) y) : K y:=by
      have seen:=(exact_support (w:=w) fresh (j+1) y).mp
        (show Seen D h s w (j+1) y from ⟨j,Nat.lt_succ_self _,m⟩)
      obtain ⟨i,it,hit⟩:=seen
      exact support i (by omega) y hit
    by_cases keep : K z
    · exact contract_mark sub state all keep
    · exact ⟨fun m=>(keep (all z m)).elim,fun m=>(keep m.1).elim⟩
  have state : ∀j,j≤n→∀z,K z→heights D h s w j z=heights K h' s w j z := by
    intro j
    induction j with
    | zero=>exact fun _=>same
    | succ j ih=>
      intro time z keep
      have prev:=ih (by omega)
      simp only [heights,localRow j (by omega) prev z,prev z keep]
  exact ⟨state t early,fun time=>localRow t time (state t early)⟩

end
end DequeGeometry.GreedyStatic
