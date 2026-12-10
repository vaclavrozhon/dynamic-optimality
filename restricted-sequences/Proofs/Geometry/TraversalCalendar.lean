import Geometry.TraversalRunAlphabet

/-! The spatial last-opposite calendar, proved directly in the literal
independent-cutoff split trace. A far date is a source on the opposite
physical side of the recipient. -/
namespace DequeTraversal.Trace
variable {n : Nat} (A : Trace n)

private theorem oriented_between {d : Bool} {u x v : Nat}
    (a : rayRank d u≤rayRank d x) (b : rayRank d x≤rayRank d v) :
    min u v≤x ∧ x≤max u v := by
  cases d <;> simp [rayRank] at * <;> omega

private theorem oriented_inside {d : Bool} {u x v : Nat}
    (a : rayRank d u<rayRank d x) (b : rayRank d x<rayRank d v) :
    min u v<x ∧ x<max u v := by
  cases d <;> simp [rayRank] at * <;> omega

private theorem flipRank (d : Bool) (x y : Nat) :
    rayRank (!d) x<rayRank (!d) y ↔ rayRank d y<rayRank d x := by
  cases d <;> simp [rayRank]

private theorem sameRank {d : Bool} {x y : Nat} (eq : rayRank d x=rayRank d y) : x=y := by
  cases d <;> simp [rayRank] at eq <;> omega

theorem live_pivot_after {k u t : Nat} (h : A.Live (u+1) k)
    (eq : A.src t=k) : u<t := by
  by_cases p : t<u+1
  · exact False.elim (h.2 t p eq)
  · omega

/-- Exact spatial span surviving the guard far source, from the genuine
near source through the predecessor of the guarding far pivot. -/
theorem calendar_guard_live {d : Bool} {t z f x : Nat} (guard : A.RunMark d t z f)
    (sx : rayRank d (A.src t)≤rayRank d x)
    (xf : rayRank d x<rayRank d (A.src f)) : A.Live (f+1) x := by
  by_cases first : rayRank d x≤rayRank d z
  · obtain ⟨lo,hi⟩:=oriented_between sx first
    exact A.live_mono (A.hit_reach guard.1.1 _ lo hi) (by have :=guard.2.1; omega)
  · have zx : rayRank d z≤rayRank d x := by omega
    obtain ⟨lo,hi⟩:=oriented_between zx (Int.le_of_lt xf)
    apply A.live_succ (A.hit_reach guard.2.2.1.1 _ (by omega) (by omega))
    intro eq; simp [eq] at xf

/-- A rightward hit from a descendant source cannot cross the already
removed far pivot. -/
theorem calendar_target_below {d : Bool} {f t y : Nat} (m : A.RayHit d t y)
    (old : f<t) (srcLow : rayRank d (A.src t)<rayRank d (A.src f)) :
    rayRank d y<rayRank d (A.src f) := by
  by_cases ok : rayRank d y<rayRank d (A.src f)
  · exact ok
  · obtain ⟨lo,hi⟩:=oriented_between (Int.le_of_lt srcLow) (show rayRank d (A.src f)≤rayRank d y by omega)
    exact False.elim ((A.hit_reach m.1 _ lo hi).2 f old rfl)

/-- Dates of two far pivots reaching across a shared right boundary
increase in reverse physical rank order. -/
theorem calendar_far_order {d : Bool} {a b x : Nat} (hit : A.RayHit (!d) a x)
    (xb : rayRank d x<rayRank d (A.src b))
    (ba : rayRank d (A.src b)<rayRank d (A.src a)) : a<b := by
  obtain ⟨lo,hi⟩:=oriented_between (Int.le_of_lt xb) (Int.le_of_lt ba)
  have alive:=A.hit_reach hit.1 (A.src b) (by omega) (by omega)
  by_cases bad : b<a
  · exact False.elim (alive.2 b bad rfl)
  · by_cases eq : a=b
    · subst b; simp at ba
    · omega

/-- Two core calendar entries over a common old-date cut. The earlier
recipient lies weakly before the later source even under lowered cutoffs. -/
theorem calendar_increasing_pair {d : Bool} {t u x y f g : Nat}
    (first : A.RunMark d t x f) (second : A.RunMark d u y g)
    (row : rayRank d (A.src t)<rayRank d (A.src u)) (fg : f<g) (old : g<t) :
    rayRank d x≤rayRank d (A.src u) := by
  have xy : rayRank d x<rayRank d y := by
    by_cases lt : rayRank d x<rayRank d y
    · exact lt
    · by_cases eq : rayRank d x=rayRank d y
      · have hEq:=sameRank eq
        subst y
        exact False.elim (first.2.2.2 g fg old second.2.2.1)
      · have mx :=first.1.2; have my:=second.1.2
        obtain ⟨v,gv,vt,op⟩:=A.intervening_opposite old second.2.2.1.1 first.1 (by omega) (by omega)
        exact False.elim (first.2.2.2 v (by omega) vt op)
  by_cases fail : rayRank d (A.src u)<rayRank d x
  · have tu:=A.ray_source_chronology first.1.1 row fail
    obtain ⟨v,tv,vu,op⟩:=A.intervening_opposite tu first.1.1 second.1 fail xy
    exact False.elim (second.2.2.2 v (by omega) vu op)
  · omega

/-- If a key receives a later real contact in a fixed live interval,
stamping its two flanks in that order forces a contact from the right
after the first flank stamp and by the second. All intermediate rows
may have independent per-ray cutoffs. -/
theorem calendar_three_key {d : Bool} {l x r p q f : Nat}
    (lx : rayRank d l<rayRank d x) (xr : rayRank d x<rayRank d r)
    (pq : p<q) (qf : q<f) (lh : A.Hit p l) (rh : A.Hit q r) (xh : A.Hit f x)
    (outer : ∀v,p<v→v≤f→
      rayRank d (A.src v)<rayRank d l ∨ rayRank d r<rayRank d (A.src v)) :
    ∃v,p<v ∧ v≤q ∧ A.RayHit (!d) v x := by
  obtain ⟨v,⟨pv,hv⟩,skip⟩:=leastDate (P:=fun u=>p<u ∧ A.Hit u x) ⟨f,by omega,xh⟩
  have vf : v≤f := by
    by_cases late : f<v
    · exact False.elim (skip f late ⟨by omega,xh⟩)
    · omega
  have cold : A.before v x≤stamp p := by
    rw [A.unhit_constant (show p+1≤v by omega)
      (fun u lo hi hit=>skip u hi ⟨by omega,hit⟩)]
    have lim:=A.before_le_stamp (p+1) x
    unfold stamp at *; omega
  have leftFail (sl : rayRank d (A.src v)<rayRank d l) : False := by
    obtain ⟨lo,hi⟩:=oriented_inside sl lx
    have lt:=A.hit_strict_interior hv lo hi
    have hot:=A.old_stamp lh pv
    omega
  rcases outer v pv vf with left|right
  · exact False.elim (leftFail left)
  · refine ⟨v,pv,?_,hv,(flipRank d _ _).2 (by omega)⟩
    by_cases bad : q<v
    · obtain ⟨lo,hi⟩:=oriented_inside xr right
      have lt:=A.hit_strict_interior hv (z:=r) (by omega) (by omega)
      have hot:=A.old_stamp rh bad
      unfold stamp at *; omega
    · omega

end DequeTraversal.Trace
