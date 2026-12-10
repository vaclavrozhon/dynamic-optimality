import Geometry.TraversalMirror

/-! A true branching source may have different sponsors at different
targets of one ray. Its opposite ray supplies the first hot guard; a
dead rank is itself a barrier. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

def StopsAt (t y p : Nat) : Prop := ¬A.Live t p ∨ A.before t y≤A.before t p

def leftBarrier (t y : Nat) : Nat→Option Nat
  | 0 => if A.StopsAt t y 0 then some 0 else none
  | x+1 => if A.StopsAt t y (x+1) then some (x+1) else leftBarrier t y x

def leftSponsor (t y : Nat) := (A.leftBarrier t y (A.src t)).getD (A.src t)

theorem barrier_exact {t y p x} (px : p≤x) (stop : A.StopsAt t y p)
    (clear : ∀z,p<z → z≤x → ¬A.StopsAt t y z) : A.leftBarrier t y x=some p := by
  induction x with
  | zero =>
    have eq : p=0 := by omega
    subst p; simp [leftBarrier,stop]
  | succ x ih =>
    by_cases e : p=x+1
    · subst p; simp [leftBarrier,stop]
    · have no:=clear (x+1) (by omega) (by omega)
      simp only [leftBarrier,no,ite_false]
      exact ih (by omega) (fun z lo hi=>clear z lo (by omega))

theorem barrier_some {t y p x} (res : A.leftBarrier t y x=some p) :
    p≤x ∧ A.StopsAt t y p ∧ ∀z,p<z → z≤x → ¬A.StopsAt t y z := by
  induction x with
  | zero =>
    by_cases h : A.StopsAt t y 0
    · simp [leftBarrier,h] at res
      subst p; exact ⟨by omega,h,by intros; omega⟩
    · simp [leftBarrier,h] at res
  | succ x ih =>
    by_cases h : A.StopsAt t y (x+1)
    · simp [leftBarrier,h] at res
      subst p; exact ⟨by omega,h,by intros; omega⟩
    · simp only [leftBarrier,h,ite_false] at res
      obtain ⟨px,hp,cl⟩:=ih res
      refine ⟨by omega,hp,?_⟩
      intro z lo hi
      by_cases e : z=x+1
      · simpa [e] using h
      · exact cl z lo (by omega)

theorem sponsor_delivers_right {s t p y} (old : A.Adjacent s p y) (st : s<t)
    (none : ∀v,s<v → v<t → ¬A.Hit v y) (next : A.Hit t y) (side : A.src t<y) :
    A.leftSponsor t y=p := by
  have g:=A.corridor old st (Nat.le_of_lt next.1) none
  have hot:=A.old_stamp old.first st
  have px : p≤A.src t := by
    by_cases pleft : A.src t<p
    · have b:=A.hit_strict_interior next (z:=p) (by omega) (by have := old.ordered; omega)
      rw [g.high] at b; omega
    · omega
  have block : A.StopsAt t y p := Or.inr (g.high ▸ hot)
  have clear : ∀z,p<z → z≤A.src t → ¬A.StopsAt t y z := by
    intro z lo hi
    have lv:=g.live z lo (by omega)
    have cold:=g.low z lo (by omega)
    have hy:=g.high
    exact fun b=>b.elim (fun h=>h lv) (fun h=>by omega)
  simp [leftSponsor,A.barrier_exact px block clear]

def sponsor (d : Bool) (t y : Nat) : Nat :=
  if d then A.leftSponsor t y else revRank n (A.mirror.leftSponsor t (revRank n y))

theorem sponsor_delivers_left {s t y p} (old : A.Adjacent s y p) (st : s<t)
    (none : ∀v,s<v → v<t → ¬A.Hit v y) (next : A.Hit t y) (side : y<A.src t) :
    A.sponsor false t y=p := by
  have yt:=(A.hit_live next).1
  have pt:=(A.hit_live old.last).1
  have tv:=A.hit_time next
  have xv:=A.src_bound t tv
  have z:=A.mirror.sponsor_delivers_right (A.mirror_adjacent old) st
    (fun v sv vt h=>none v sv vt ((A.mirror_hit (by omega) yt).mp h))
    ((A.mirror_hit tv yt).mpr next) (by rw [mirror_src]; unfold revRank; omega)
  simp [sponsor,z,rev_rev pt]

/-- On the left of its current source a nonsource sponsor leaves every
strictly intermediate key (and the current source) alive and cold. -/
theorem sponsor_left_span {t y p} (e : A.leftSponsor t y=p) (ne : p≠A.src t) :
    p<A.src t ∧ A.StopsAt t y p ∧
      ∀z,p<z → z≤A.src t → A.Live t z ∧ A.before t z<A.before t y := by
  cases h : A.leftBarrier t y (A.src t) with
  | none => simp [leftSponsor,h] at e; omega
  | some k =>
    have eq : k=p := by simpa [leftSponsor,h] using e
    subst k
    obtain ⟨le,stop,clear⟩:=A.barrier_some h
    refine ⟨by omega,stop,?_⟩
    intro z lo hi
    have no:=clear z lo hi
    exact ⟨Classical.byContradiction (fun nz=>no (Or.inl nz)),
      Classical.byContradiction (fun nz=>no (Or.inr (by omega)))⟩

end
end DequeTraversal.Trace
