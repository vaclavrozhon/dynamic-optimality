import Geometry.TraversalTrace

/-! The open gap between consecutive past records remains cold through the
next touch of its right guard, even if the left guard is deleted earlier.
At an endpoint-minimum return this forces one of two neighboring pivots. -/
namespace DequeTraversal.Trace
variable {n : Nat} (A : Trace n)

structure Adjacent (s p y : Nat) : Prop where
  ordered : p<y
  exterior : A.src s<p ∨ y<A.src s
  first : A.Hit s p
  last : A.Hit s y
  between : ∀z,p<z→z<y→¬A.Hit s z

def MinRow (t : Nat) : Prop := ∀z,A.Reach t (A.src t) z→A.src t≤z
def MaxRow (t : Nat) : Prop := ∀z,A.Reach t (A.src t) z→z≤A.src t

structure GapState (s p y t : Nat) : Prop where
  live : ∀z,p<z→z≤y→A.Live t z
  low : ∀z,p<z→z<y→A.before t z<stamp s
  high : A.before t y=stamp s

theorem Adjacent.live_between {s p y} (a : A.Adjacent s p y) {k}
    (pk : p≤k) (ky : k≤y) : A.Live s k := by
  rcases a.exterior with l|r
  · exact A.hit_reach a.last k (by omega) (by omega)
  · exact A.hit_reach a.first k (by omega) (by omega)

theorem gap_start {s p y} (a : A.Adjacent s p y) : A.GapState s p y (s+1) := by
  refine ⟨?_,?_,A.stamp_of_hit a.last⟩
  · intro k pk ky
    exact A.live_succ (Adjacent.live_between A a (by omega) ky) (by rcases a.exterior with l|r <;> omega)
  · intro k pk ky
    rw [A.no_update (a.between k pk ky)]
    exact A.before_le_stamp s k

theorem gap_pivot_hits {s p y t} (g : A.GapState s p y t) (tv : t<n)
    (px : p<A.src t) (xy : A.src t≤y) : A.Hit t y := by
  by_cases eq : A.src t=y
  · simpa [eq] using A.hit_source tv
  apply A.fresh_right tv (by omega)
  · intro k kl kr; exact g.live k (by omega) (by omega)
  · intro k kl kr; rw [g.high]; exact g.low k (by omega) kr

theorem gap_step {s p y t} (a : A.Adjacent s p y) (g : A.GapState s p y t)
    (st : s<t) (tv : t<n) (absent : ¬A.Hit t y) : A.GapState s p y (t+1) := by
  have outside : ¬(p<A.src t ∧ A.src t≤y) := fun h => absent (A.gap_pivot_hits g tv h.1 h.2)
  have untouched : ∀k,p<k→k<y→¬A.Hit t k := by
    intro k pk ky hit
    have cold := g.low k pk ky
    have old := A.old_stamp a.first st
    by_cases left : A.src t<p
    · have blocked := A.hit_strict_interior hit (z:=p) (by omega) (by omega)
      omega
    by_cases same : A.src t=p
    · have dir : A.src t<k := by omega
      have cutoff : min (A.rightCut t) (A.before t (A.src t)) < A.before t k := by
        rcases hit.2.2 with e|h|h
        · omega
        · exact h.2.1
        · omega
      apply absent
      refine ⟨tv,?_,Or.inr (Or.inl ⟨by omega,?_,?_⟩)⟩
      · intro z zl zr
        by_cases e : z=p
        · subst z; rw [←same]; exact A.source_live tv
        · exact g.live z (by omega) (by omega)
      · rw [g.high]; omega
      · intro z zl zr; rw [g.high]; exact g.low z (by omega) zr
    · have blocked := A.hit_strict_interior hit (z:=y) (by omega) (by omega)
      rw [g.high] at blocked; omega
  refine ⟨?_,?_,?_⟩
  · intro k pk ky; exact A.live_succ (g.live k pk ky) (by omega)
  · intro k pk ky; rw [A.no_update (untouched k pk ky)]; exact g.low k pk ky
  · rw [A.no_update absent,g.high]

theorem corridor {s p y u} (a : A.Adjacent s p y) (su : s<u) (bound : u≤n)
    (unhit : ∀v,s<v→v<u→¬A.Hit v y) : A.GapState s p y u := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases eq : u=s
    · subst u; exact A.gap_start a
    · exact A.gap_step a (ih (by omega) (by omega) (fun v lo hi => unhit v lo (by omega)))
        (by omega) (by omega) (unhit u (by omega) (by omega))

def NoPivot (s u p y : Nat) : Prop := ∀v,s<v→v<u→¬(p≤A.src v ∧ A.src v≤y)

structure PriorBoundary (s u p y : Nat) : Prop where
  neighbor : A.src u=p+1
  colder : A.before u (A.src u)<stamp s
  absentOpen : A.NoPivot s u (p+1) y
  departed : ∃v,s<v ∧ v<u ∧ A.src v=p ∧ A.NoPivot s v p y

theorem return_min {s u p y} (a : A.Adjacent s p y) (su : s<u)
    (unhit : ∀v,s<v→v<u→¬A.Hit v y) (hit : A.Hit u y)
    (right : A.src u<y) (minimum : A.MinRow u) :
    (A.src u=p ∧ stamp s≤A.before u (A.src u) ∧ A.NoPivot s u p y) ∨
      A.PriorBoundary s u p y := by
  have g := A.corridor a su (Nat.le_of_lt (A.hit_time hit)) unhit
  have noOpen : A.NoPivot s u (p+1) y := by
    intro v sv vu h
    exact (g.live (A.src v) (by omega) h.2).2 v vu rfl
  have old := A.old_stamp a.first su
  have lower : p≤A.src u := by
    by_cases l : A.src u<p
    · have blocked := A.hit_strict_interior hit (z:=p) (by omega) (by have := a.ordered; omega)
      rw [g.high] at blocked; omega
    · omega
  by_cases same : A.src u=p
  · refine Or.inl ⟨same,by simpa [same] using old,?_⟩
    intro v sv vu h
    by_cases eq : A.src v=p
    · exact (A.source_live (A.hit_time hit)).2 v vu (by omega)
    · exact noOpen v sv vu ⟨by omega,h.2⟩
  · have px : p<A.src u := by omega
    have near : A.src u=p+1 := by
      have lo := minimum (p+1) (by
        intro k kl kr; exact g.live k (by omega) (by omega))
      omega
    have gone : ¬A.Live u p := by
      intro still
      have lo := minimum p (by
        intro k kl kr
        by_cases eq : k=p
        · simpa [eq] using still
        · exact g.live k (by omega) (by omega))
      omega
    have witness : ∃v,v<u ∧ A.src v=p := by
      by_cases yes : ∃v,v<u ∧ A.src v=p
      · exact yes
      · exact False.elim (gone ⟨(A.hit_live a.first).1,fun v vu eq => yes ⟨v,vu,eq⟩⟩)
    obtain ⟨v,vu,ev⟩ := witness
    have sv : s<v := by
      have live := A.hit_live a.first
      have diff : A.src s≠p := by rcases a.exterior with l|r <;> have := a.ordered <;> omega
      by_cases vs : v<s
      · exact False.elim (live.2 v vs ev)
      · have ne : v≠s := fun e => diff (e ▸ ev)
        omega
    refine Or.inr ⟨near,g.low _ px right,noOpen,v,sv,vu,ev,?_⟩
    intro q sq qv h
    by_cases eq : A.src q=p
    · exact (A.source_live (show v<n by have := A.hit_time hit; omega)).2 q qv (by omega)
    · exact noOpen q sq (by omega) ⟨by omega,h.2⟩

end DequeTraversal.Trace
