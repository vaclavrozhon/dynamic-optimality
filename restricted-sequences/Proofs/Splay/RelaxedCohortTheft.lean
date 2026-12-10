import Splay.RelaxedCohortRounds

/-! Between two active rounds of a tracked cohort, at most one member can
be detached from the tail of a parked list. The first detached member
remains alive above every lower member. An existing private forest
cannot newly contain the first detached key before the lower key wins. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open Forest

theorem no_gain {H : Trace κ} {t x : Nat} {X : Forest} (valid : t<H.n)
    (alive : t < x) (own : (H.atTime t).Has x X) (no : ∀y,¬H.Capture t x y) :
    ∃Y,(H.atTime (t+1)).Has x Y ∧ ∀y∈Y.labels,y∈X.labels := by
  have st := H.step t valid
  generalize pairsEq : H.pairs t = es at st
  generalize before : H.atTime t = a at st own no
  generalize after : H.atTime (t+1) = b at st ⊢
  generalize opEq : H.op t = op at st no
  cases st with
  | push w a _ _ | pushMax w a _ _ => exact ⟨X,by simp [own],fun _ m=>m⟩
  | pop K m bound =>
    rcases has_cons.mp own with ⟨eq,_⟩|m|m
    · omega
    · exact ⟨X,by simp [m],fun _ h=>h⟩
    · have stay := same_children _ m (fun y link=>no y (by simpa [Trace.Capture,pairsEq] using link))
      exact ⟨X,by simp [stay],fun _ h=>h⟩
  | shift pre kids Y p y =>
    by_cases eq : x=p
    · subst x
      have old := has_unique (by simpa [before] using H.ordered t (by omega)) own
        (show (pre++one p (kids++one y Y)).Has p (kids++one y Y) by simp)
      subst X
      exact ⟨kids,by simp,fun w m=>by simp [m]⟩
    · refine ⟨X,?_,fun _ h=>h⟩
      simp only [has_append,has_one] at own ⊢
      grind

theorem no_gain_between {H : Trace κ} {i j x : Nat} {X : Forest}
    (ij : i ≤ j) (valid : j≤H.n) (survives : j ≤ x) (own : (H.atTime i).Has x X)
    (no : ∀t,i ≤ t→t < j→∀y,¬H.Capture t x y) :
    ∃Y,(H.atTime j).Has x Y ∧ ∀y∈Y.labels,y∈X.labels :=
  interval_induction (P:=fun t=>∃Y,(H.atTime t).Has x Y ∧ ∀y∈Y.labels,y∈X.labels) ij
    ⟨X,own,fun _ h=>h⟩ (by
      intro t lo hi h
      obtain ⟨A,prior,sub⟩ := h
      obtain ⟨B,next,less⟩ := no_gain (by omega) (by omega) prior (no t lo hi)
      exact ⟨B,next,fun y m=>sub y (less y m)⟩)

private theorem larger_inside_global {a : Forest} {x y : Nat} (g : a.Global x) (ord : a.Ordered)
    (xy : x < y) (live : y∈a.labels) : ∃X,a.Has x X ∧ y∈X.labels := by
  obtain ⟨pre,K,rfl⟩ := g
  have low := (List.pairwise_append.mp (show (pre.labels++(one x K).labels).Pairwise (·<·) by simpa [Ordered] using ord)).2.2
  simp only [labels_append,one,labels,List.append_nil,List.mem_append,List.mem_cons] at live
  refine ⟨K,by simp,?_⟩
  rcases live with m|eq|m
  · have bad := low y m x (by simp [one,labels]); omega
  · omega
  · exact m

theorem Motion.shifted_member {t op a b es xs ys} (m : Motion κ t op a b es xs ys)
    {y} (cut : op=.shift y) (here : y∈xs) : xs=ys++[y] := by
  cases m with
  | quiet xs nf _ => exact (nf y here (.inl cut)).elim
  | steal ys w op => rw [op] at cut; rw [Op.shift.inj cut]
  | round _ _ _ _ row _ => rw [row] at cut; contradiction

theorem two_promotions_need_round {H : Trace κ} {s seed} (F : Follow H s seed) {i j y z : Nat}
    (start : s ≤ i) (order : i < j) (endT : j<H.n)
    (one : H.op i=.shift y) (two : H.op j=.shift z)
    (yi : y∈F.members i) (zj : z∈F.members j) :
    ∃u,i < u ∧ u < j ∧ Active H u (F.members u) := by
  classical
  apply Classical.byContradiction
  intro never
  have atI := F.next i start (by omega)
  have surviving := (F.shrinks (show s ≤ i+1 by omega) (show i+1 ≤ j by omega) (by omega)).subset zj
  have split := atI.shifted_member one yi
  have sorted := (F.placed i start (by omega)).sorted (H.ordered i (by omega))
  rw [split] at sorted
  have zy := (List.pairwise_append.mp sorted).2.2 z surviving y (by simp)
  have gy := (H.step i (by omega)).root_after (.inr (.inl one))
  have gz := (H.step j endT).root_after (.inr (.inl two))
  have validZi := (F.placed (i+1) (by omega) (by omega)).alive surviving
  obtain ⟨K,old⟩ := has_of_key validZi
  have outer : y∉K.labels := by
    intro m
    have not := root_not_below (H.ordered (i+1) (by omega)) old m
    obtain ⟨A,B,eq⟩ := gy
    exact not (by rw [eq]; simp [Forest.one,roots])
  have late := H.live_before_death (by omega : j+1≤H.n) (global_live gz)
  have yLive := H.survives_until (by omega : i+1 ≤ j+1) (by omega) (global_live gy) (by omega)
  obtain ⟨K',next,inside⟩ := larger_inside_global gz (H.ordered _ (by omega)) zy yLive
  have no : ∀t,i+1 ≤ t→t < j+1→∀w,¬H.Capture t z w := by
    intro u iu uj w capture
    have fired := (H.capture_installs (by omega) capture).1
    have neq : u≠j := by rintro rfl; rw [two] at fired; contradiction
    have held := (F.shrinks (show s ≤ u by omega) (show u ≤ j by omega) (by omega)).subset zj
    have root := ((H.capture_path capture).interior (H.ordered u (by omega))).1
    exact never ⟨u,by omega,by omega,fired,z,held,root⟩
  obtain ⟨X,now,sub⟩ := no_gain_between (by omega : i+1 ≤ j+1) (by omega) late old no
  have same := has_unique (H.ordered _ (by omega)) now next
  exact outer (sub y (same ▸ inside))

/-- Two first physical FAR cuts with a large cohort still present at the second
must enclose a productive active round. Below this size at most κ+1 individual
cuts can remain, since each loses its own current target. -/
theorem two_promotions_need_productive {H : Trace κ} {s seed} (F : Follow H s seed)
    {i j y z : Nat} (start : s ≤ i) (order : i < j) (endT : j<H.n)
    (one : H.op i=.shift y) (two : H.op j=.shift z)
    (yi : y∈F.members i) (zj : z∈F.members j) (large : κ+1<(F.members j).length) :
    ∃u,i < u ∧ u < j ∧ u∈F.dates := by
  obtain ⟨u,iu,uj,active⟩:=two_promotions_need_round F start order endT one two yi zj
  have old:=(F.shrinks (show s ≤ u by omega) (show u ≤ j by omega) endT.le).length_le
  have post:=(F.next u (by omega) (by omega)).of_active active.1 active.2
  exact ⟨u,iu,uj,F.mem_dates.mpr ⟨by omega,by omega,by omega,active,by omega⟩⟩

end DequeSplay.Relaxed.Cohort

namespace DequeSplay.Relaxed.Cohort.Follow
open Forest

/-- All steals in a prefix have distinct earlier-round counts while large.
From the first small steal onward, every stolen key belongs to one fixed
list of size at most κ+1. -/
theorem theft_prefix_card {κ : Nat} {H : Trace κ} {s seed} (F : Follow H s seed)
    (horizon : Nat) (E : Finset Nat)
    (paid : ∀y∈E,∃t,s≤t ∧ t<horizon ∧ t<H.n ∧ y∈F.members t ∧ H.op t=.shift y) :
    E.card ≤ (F.dates.filter (·<horizon)).length+(κ+3) := by
  classical
  let time (y : Nat) := if h:y∈E then Classical.choose (paid y h) else 0
  have ticket {y : Nat} (mem : y∈E) :
      s≤time y ∧ time y<horizon ∧ time y<H.n ∧ y∈F.members (time y) ∧ H.op (time y)=.shift y := by
    simpa [time,mem] using Classical.choose_spec (paid y mem)
  let B:=E.filter (fun y=>κ+1<(F.members (time y)).length)
  let S:=E.filter (fun y=>(F.members (time y)).length≤κ+1)
  let D:=(F.dates.filter (·<horizon)).toFinset
  let rank (y : Nat):=(D.filter (·<time y)).card
  have small : S.card≤κ+1 := by
    rcases S.eq_empty_or_nonempty with empty|non
    · simp [empty]
    obtain ⟨y,ys,earliest⟩:=S.exists_min_image time non
    have old:=ticket (Finset.mem_filter.mp ys).1
    have bound: S ⊆ (F.members (time y)).toFinset := by
      intro z zs
      have now:=ticket (Finset.mem_filter.mp zs).1
      exact List.mem_toFinset.mpr ((F.shrinks old.1 (earliest _ zs) now.2.2.1.le).subset now.2.2.2.1)
    exact (Finset.card_le_card bound).trans ((List.toFinset_card_le _).trans (Finset.mem_filter.mp ys).2)
  have big : B.card≤D.card+1 := by
    apply (Finset.card_le_card_of_injOn (s:=B) (t:=Finset.range (D.card+1)) rank
      (fun y _=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset ..)))) ?_).trans_eq (Finset.card_range _)
    intro x xm y ym same
    have tx:=ticket (Finset.mem_filter.mp xm).1
    have ty:=ticket (Finset.mem_filter.mp ym).1
    have sep {x y : Nat} (xm : x∈B) (ym : y∈B) (order : time x<time y) : rank x<rank y := by
      have tx:=ticket (Finset.mem_filter.mp xm).1
      have ty:=ticket (Finset.mem_filter.mp ym).1
      obtain ⟨u,lo,hi,dt⟩:=two_promotions_need_productive F tx.1 order ty.2.2.1 tx.2.2.2.2 ty.2.2.2.2
        tx.2.2.2.1 ty.2.2.2.1 (Finset.mem_filter.mp ym).2
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset (by
        intro t m
        obtain ⟨td,tt⟩:=Finset.mem_filter.mp m
        exact Finset.mem_filter.mpr ⟨td,tt.trans order⟩)).mpr
      have ud : u∈D := by simp [D,dt,hi.trans ty.2.1]
      exact ⟨u,Finset.mem_filter.mpr ⟨ud,hi⟩,fun present=>by have := (Finset.mem_filter.mp present).2; omega⟩
    rcases lt_trichotomy (time x) (time y) with lt|eq|gt
    · exact (Nat.ne_of_lt (sep xm ym lt) same).elim
    · exact Op.shift.inj (tx.2.2.2.2.symm.trans (eq ▸ ty.2.2.2.2))
    · exact (Nat.ne_of_lt (sep ym xm gt) same.symm).elim
  have cover : E=B∪S := by
    ext y
    by_cases sz : κ+1<(F.members (time y)).length
    · simp [B,S,sz]
    · simp [B,S,sz,Nat.le_of_not_gt sz]
  have total := Finset.card_union_le B S
  rw [←cover] at total
  have len : D.card≤(F.dates.filter (·<horizon)).length := List.toFinset_card_le _
  omega

end DequeSplay.Relaxed.Cohort.Follow
