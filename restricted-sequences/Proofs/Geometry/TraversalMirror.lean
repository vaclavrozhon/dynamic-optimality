import Geometry.TraversalCorridor

/-! Exact reversal of rank order and of the two independent query cutoffs. -/
namespace DequeTraversal
def revRank (n k : Nat) := n-1-k

theorem rev_lt {n x} (h : x<n) : revRank n x<n := by unfold revRank; omega
theorem rev_rev {n x} (h : x<n) : revRank n (revRank n x)=x := by unfold revRank; omega

namespace Trace
variable {n : Nat} (A : Trace n)

def mirror : Trace n where
  src t := revRank n (A.src t)
  src_bound t h := rev_lt (A.src_bound t h)
  src_inj t u ht hu eq := A.src_inj t u ht hu (by
    have := A.src_bound t ht; have := A.src_bound u hu; unfold revRank at eq; omega)
  src_surj x h := by
    obtain ⟨t,ht,et⟩ := A.src_surj _ (rev_lt h)
    exact ⟨t,ht,by rw [et,rev_rev h]⟩
  initial k := A.initial (revRank n k)
  initial_le k := A.initial_le _
  leftCut := A.rightCut
  rightCut := A.leftCut

@[simp] theorem mirror_src (t : Nat) : A.mirror.src t=revRank n (A.src t) := rfl

theorem mirror_live {t x} (tv : t≤n) (hx : x<n) :
    A.mirror.Live t (revRank n x) ↔ A.Live t x := by
  constructor
  · intro h
    refine ⟨hx, fun v hv eq => h.2 v hv ?_⟩
    rw [mirror_src,eq]
  · intro h
    refine ⟨rev_lt hx,fun v hv eq => h.2 v hv ?_⟩
    rw [mirror_src] at eq
    have := A.src_bound v (by omega); unfold revRank at eq; omega

theorem mirror_reach {t x y} (tv : t≤n) (hx : x<n) (hy : y<n) :
    A.mirror.Reach t (revRank n x) (revRank n y) ↔ A.Reach t x y := by
  constructor
  · intro h k kl kr
    have hk : k<n := by omega
    apply (A.mirror_live tv hk).mp
    apply h <;> unfold revRank <;> omega
  · intro h k kl kr
    have hk : k<n := by unfold revRank at *; omega
    rw [←rev_rev hk]; apply (A.mirror_live tv (rev_lt hk)).mpr
    apply h <;> unfold revRank at * <;> omega

theorem mirror_mark {t y} (ht : t<n) (hy : y<n) (h g : Nat→Int)
    (same : ∀k,k<n→g (revRank n k)=h k) :
    A.mirror.Mark t g (revRank n y) ↔ A.Mark t h y := by
  have hs := A.src_bound t ht
  have anti : ∀a b,a<n→b<n→(revRank n a<revRank n b ↔ b<a) := by
    unfold revRank; intros; omega
  have eqv : (revRank n y=revRank n (A.src t)) ↔ y=A.src t := by
    unfold revRank; omega
  simp only [Mark,mirror_src,A.mirror_reach (Nat.le_of_lt ht) hs hy,eqv,
    anti _ _ hs hy,anti _ _ hy hs,same y hy,same (A.src t) hs]
  constructor
  · rintro ⟨tv,live,mark⟩
    refine ⟨tv,live,?_⟩
    rcases mark with eq | ⟨d,cut,rec⟩ | ⟨d,cut,rec⟩
    · exact Or.inl eq
    · refine Or.inr (Or.inr ⟨d,cut,?_⟩)
      intro z lo hi
      have hz : z<n := by omega
      rw [←same z hz]; apply rec <;> apply (anti _ _ (by omega) (by omega)).mpr <;> omega
    · refine Or.inr (Or.inl ⟨d,cut,?_⟩)
      intro z lo hi
      have hz : z<n := by omega
      rw [←same z hz]; apply rec <;> apply (anti _ _ (by omega) (by omega)).mpr <;> omega
  · rintro ⟨tv,live,mark⟩
    refine ⟨tv,live,?_⟩
    rcases mark with eq | ⟨d,cut,rec⟩ | ⟨d,cut,rec⟩
    · exact Or.inl eq
    · refine Or.inr (Or.inr ⟨d,cut,?_⟩)
      intro z lo hi
      have hz : z<n := by unfold revRank at *; omega
      have hzr := same (revRank n z) (rev_lt hz)
      rw [rev_rev hz] at hzr; rw [hzr]; apply rec <;> unfold revRank at * <;> omega
    · refine Or.inr (Or.inl ⟨d,cut,?_⟩)
      intro z lo hi
      have hz : z<n := by unfold revRank at *; omega
      have hzr := same (revRank n z) (rev_lt hz)
      rw [rev_rev hz] at hzr; rw [hzr]; apply rec <;> unfold revRank at * <;> omega

theorem mirror_before {t} (ht : t≤n) : ∀k,k<n→A.mirror.before t (revRank n k)=A.before t k := by
  induction t with
  | zero => intro k hk; change A.initial (revRank n (revRank n k)) = _; rw [rev_rev hk]; rfl
  | succ t ih =>
    intro k hk
    have tv : t<n := by omega
    have coincides := A.mirror_mark tv hk (A.before t) (A.mirror.before t) (ih (by omega))
    change (A.mirror.Hit t (revRank n k) ↔ A.Hit t k) at coincides
    by_cases h : A.Hit t k
    · rw [A.stamp_of_hit h,A.mirror.stamp_of_hit (coincides.mpr h)]
    · rw [A.no_update h,A.mirror.no_update (fun hh => h (coincides.mp hh)),ih (by omega) k hk]

theorem mirror_hit {t y} (ht : t<n) (hy : y<n) : A.mirror.Hit t (revRank n y) ↔ A.Hit t y :=
  A.mirror_mark ht hy _ _ (A.mirror_before (Nat.le_of_lt ht))

theorem mirror_adjacent {s p y} (a : A.Adjacent s p y) :
    A.mirror.Adjacent s (revRank n y) (revRank n p) := by
  have hs := A.hit_time a.first
  have hp := (A.hit_live a.first).1
  have hy := (A.hit_live a.last).1
  have hx := A.src_bound s hs
  refine ⟨by have := a.ordered; unfold revRank; omega,?_,(A.mirror_hit hs hy).mpr a.last,
    (A.mirror_hit hs hp).mpr a.first,?_⟩
  · rw [mirror_src]; rcases a.exterior with l|r <;> unfold revRank <;> omega
  · intro z lo hi hit
    have hz := (A.mirror.hit_live hit).1
    have old := (A.mirror_hit hs (rev_lt hz)).mp (by simpa [rev_rev hz] using hit)
    exact a.between (revRank n z) (by unfold revRank at *; omega) (by unfold revRank at *; omega) old

theorem mirror_min {u} (v : u<n) (m : A.MaxRow u) : A.mirror.MinRow u := by
  intro z hz
  have hsrc := A.src_bound u v
  have hzv := (hz z (Nat.min_le_right ..) (Nat.le_max_right ..)).1
  have moved := (A.mirror_reach (Nat.le_of_lt v) hsrc (rev_lt hzv)).mp
    (by simpa [rev_rev hzv] using hz)
  have := m _ moved; rw [mirror_src]; unfold revRank at *; omega

theorem mirror_noPivot {s u p y} (tv : u≤n) (hp : p<n) (hy : y<n) :
    A.mirror.NoPivot s u (revRank n y) (revRank n p) ↔ A.NoPivot s u p y := by
  constructor <;> intro h v sv vu bet <;> apply h v sv vu
  · rw [mirror_src]; have := A.src_bound v (by omega); unfold revRank; omega
  · rw [mirror_src] at bet; have := A.src_bound v (by omega); unfold revRank at bet; omega

structure MaxPriorBoundary (s u y p : Nat) : Prop where
  neighbor : p=A.src u+1
  colder : A.before u (A.src u)<stamp s
  absentOpen : ∀v,s<v→v<u→¬(y≤A.src v ∧ A.src v<p)
  departed : ∃v,s<v ∧ v<u ∧ A.src v=p ∧ A.NoPivot s v y p

theorem return_max {s u y p} (a : A.Adjacent s y p) (su : s<u)
    (unhit : ∀v,s<v→v<u→¬A.Hit v y) (hit : A.Hit u y)
    (left : y<A.src u) (maximum : A.MaxRow u) :
    (A.src u=p ∧ stamp s≤A.before u (A.src u) ∧ A.NoPivot s u y p) ∨
      A.MaxPriorBoundary s u y p := by
  have tv := A.hit_time hit
  have hy := (A.hit_live a.first).1
  have hp := (A.hit_live a.last).1
  have hx := A.src_bound u tv
  have out := A.mirror.return_min (A.mirror_adjacent a) su
    (fun v sv vu h => unhit v sv vu ((A.mirror_hit (by omega) hy).mp h))
    ((A.mirror_hit tv hy).mpr hit)
    (by rw [mirror_src]; unfold revRank; omega) (A.mirror_min tv maximum)
  have coldEq := A.mirror_before (Nat.le_of_lt tv) (A.src u) hx
  rcases out with ⟨eq,heat,abs⟩|next
  · rw [mirror_src] at eq heat
    refine Or.inl ⟨by unfold revRank at eq; omega,by rwa [coldEq] at heat,
      (A.mirror_noPivot (by omega) hy hp).mp abs⟩
  · have eq := next.neighbor
    have cold := next.colder
    rw [mirror_src] at eq cold
    refine Or.inr ⟨by unfold revRank at eq; omega,by rwa [coldEq] at cold,?_,?_⟩
    · intro v sv vu h
      apply next.absentOpen v sv vu
      rw [mirror_src]; have := A.src_bound v (by omega); unfold revRank; omega
    · obtain ⟨v,sv,vu,e,no⟩ := next.departed
      rw [mirror_src] at e
      refine ⟨v,sv,vu,?_,(A.mirror_noPivot (by omega) hy hp).mp no⟩
      have := A.src_bound v (by omega); unfold revRank at e; omega

end Trace
end DequeTraversal
