import Geometry.Switch
import Init.Data.List.Perm

/-! Exclusion of the relaxed calendar oscillator. Dates and physical lifetimes
are naturals, without any prescribed ordering of the rows within either side
group. The physical interface below lists the model obligations separately. -/
namespace DequeOscillator
open DequeSwitch

/-- Rows numbered `start`, ..., `start + n - 1`, in increasing order. -/
private def rowsFrom (row : Nat → Row) (start : Nat) : Nat → List Row
  | 0 => []
  | n+1 => row start :: rowsFrom row (start+1) n

private theorem replay {state : Nat → Window} {row : Nat → Row} (start n : Nat)
    (succ : ∀ t, start ≤ t → t < start+n → step (state t) (row t) = state (t+1))
    (fresh : ∀ t, start ≤ t → t < start+n → Fresh (state t) (row t)) :
    let rows := rowsFrom row start n
    run (state start) rows = state (start+n) ∧ Legal (state start) rows ∧
      ∀ test : Window → Row → Prop, During test (state start) rows ↔
        ∃ t, start ≤ t ∧ t < start+n ∧ test (state t) (row t) := by
  induction n generalizing start with
  | zero => simp [rowsFrom, run, Legal, During]; intros; omega
  | succ n ih =>
    have next := succ start (by omega) (by omega)
    have sub := ih (start+1) (fun t lo hi => succ t (by omega) (by omega))
      (fun t lo hi => fresh t (by omega) (by omega))
    dsimp only [rowsFrom,run,Legal,During]
    rw [next]
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using sub.1,
      ⟨fresh start (by omega) (by omega),sub.2.1⟩,?_⟩
    intro test
    rw [sub.2.2]
    constructor
    · rintro (now | ⟨t,lo,hi,h⟩)
      · exact ⟨start,by omega,by omega,now⟩
      · exact ⟨t,by omega,by omega,h⟩
    · rintro ⟨t,lo,hi,h⟩
      by_cases eq : t=start
      · exact Or.inl (eq ▸ h)
      · exact Or.inr ⟨t,by omega,by omega,h⟩

/-- Exact time-indexed projection onto the fixed triple's whole interval.
Projection can change between pairs of the oscillator. A physical far mark
on a witness is a hit on the corresponding side; a far hit of the projected
pivot is a physical far contact on that same key and date. -/
structure View (far : Nat → Nat → Prop) (l x r p f : Nat)
    (marked : Nat → Nat → Prop := far) where
  state : Nat → Window
  row : Nat → Row
  nextState : ∀ t, p ≤ t → t ≤ f → step (state t) (row t) = state (t+1)
  fresh : ∀ t, p ≤ t → t ≤ f → Fresh (state t) (row t)
  leftMark : ∀ t, p ≤ t → t ≤ f → marked l t → leftHit (state t) (row t)
  rightMark : ∀ t, p ≤ t → t ≤ f → marked r t → rightHit (state t) (row t)
  pivotMark : ∀ t, p ≤ t → t ≤ f → marked x t → pivotHit (state t) (row t)
  reflectFar : ∀ t, p ≤ t → t ≤ f → farPivot (state t) (row t) → far x t

theorem view_switch {far marked : Nat → Nat → Prop} {l x r p q f : Nat}
    (v : View far l x r p f marked) (pq : p<q) (qf : q<f)
    (left : marked l p) (right : marked r q) (later : marked x f) :
    ∃ t, p<t ∧ t≤q ∧ far x t := by
  have hmid := replay (state := v.state) (row := v.row) (p+1) (q-p)
    (fun t lo hi => v.nextState t (by omega) (by omega))
    (fun t lo hi => v.fresh t (by omega) (by omega))
  have hend := replay (state := v.state) (row := v.row) (q+1) (f-q)
    (fun t lo hi => v.nextState t (by omega) (by omega))
    (fun t lo hi => v.fresh t (by omega) (by omega))
  have ep : p+1+(q-p)=q+1 := by omega
  rw [ep] at hmid
  have hs := v.nextState p (by omega) (by omega)
  have rightSeen := (hmid.2.2 rightHit).2 ⟨q,by omega,by omega,v.rightMark q (by omega) (by omega) right⟩
  have pivotSeen := (hend.2.2 pivotHit).2 ⟨f,by omega,by omega,v.pivotMark f (by omega) (by omega) later⟩
  have hit := permanent_switch (v.state p) (v.row p) (rowsFrom v.row (p+1) (q-p))
    (rowsFrom v.row (q+1) (f-q)) (v.fresh p (by omega) (by omega))
    (v.leftMark p (by omega) (by omega) left)
    (hs ▸ hmid.2.1) (hs ▸ rightSeen)
    (by rw [hs,hmid.1]; exact hend.2.1) (by rw [hs,hmid.1]; exact pivotSeen)
  rw [hs] at hit
  obtain ⟨t,lo,hi,h⟩ := (hmid.2.2 farPivot).1 hit
  exact ⟨t,by omega,by omega,v.reflectFar t (by omega) (by omega) h⟩

/-- General physical obligations: strict live interval at far contact,
stack nesting and clock heights. Birth and death are per-lifetime. `before`
is the height immediately before the indicated row; `touch` includes both
near and far. The projection obligation asks for a scan trace, not a switch. -/
structure Calendar where
  birth : Nat → Nat
  death : Nat → Nat
  source : Nat → Nat
  before : Nat → Nat → Nat
  touch : Nat → Nat → Prop
  far : Nat → Nat → Prop
  deathUnique : ∀ {x y}, death x = death y → x=y
  farTouch : ∀ {x t}, far x t → touch x t
  farLive : ∀ {x t}, far x t → birth x<t ∧ t<death x
  stampPersists : ∀ {x t u}, touch x t → t<u → u<death x → t≤before x u
  stackNesting : ∀ {x y t}, birth x<t → t≤death x → birth y<t → t≤death y →
    death x<death y → birth y<birth x
  project : ∀ {l x r p f}, death l<death x → death x<death r → p≤f →
    birth l<p → f<death l → birth x<p → f<death x → birth r<p → f<death r →
    Nonempty (View far l x r p f)

/-- A certified nonsource calendar entry. Intrinsic qualification is against
*every* currently nearer live key's full pre-row height, not merely the
heights selected on this row. `latest` prevents two labels on a single live
key from masquerading as two physical targets. -/
structure Entry (s : Calendar) where
  row : Nat
  date : Nat
  key : Nat
  dateBefore : date<row
  sourceBirth : s.birth (s.source row)<date
  sourceDeath : s.death (s.source row)=row
  targetSurvives : row<s.death key
  farMark : s.far key date
  nearMark : s.touch key row
  latest : ∀ {t}, s.far key t → t<row → t≤date
  qualifies : ∀ {z}, s.birth z<row → row≤s.death z → s.death z<s.death key → s.before z row<date

/-- Two increasing rows with increasing far dates, both known before the
first row, force the first physical target to die no later than the second
row. This is derived from the height certificates rather than assumed. -/
theorem increasing_pair {s : Calendar} (a b : Entry s) (rows : a.row<b.row)
    (cols : a.date<b.date) (old : b.date<a.row) : s.death a.key≤b.row := by
  apply Classical.byContradiction
  intro survives
  have ha := s.farLive a.farMark
  have hb := s.farLive b.farMark
  rcases Nat.lt_trichotomy (s.death a.key) (s.death b.key) with less | eq | greater
  · have floor := s.stampPersists a.nearMark rows (by omega : b.row<s.death a.key)
    have cut := b.qualifies (by omega : s.birth a.key<b.row) (by omega) less
    omega
  · have eqKey := s.deathUnique eq
    have farA : s.far a.key b.date := eqKey ▸ b.farMark
    have latest := a.latest farA old
    omega
  · have floor := s.stampPersists (s.farTouch b.farMark) old (by have := b.targetSurvives; omega)
    have cut := a.qualifies (by omega : s.birth b.key<a.row) (by have := b.targetSurvives; omega) greater
    omega

abbrev Pair (s : Calendar) := Entry s × Entry s

/-- Only the displayed chronological separation between the five row groups
is required. All indexing order *within* the two side groups is column order;
there is no inequality at all among their individual near rows. -/
structure FiveGroups (s : Calendar) where
  guard : Entry s
  center : Entry s
  afterCenter : Entry s
  pairs : List (Pair s)
  centerRows : center.row<afterCenter.row
  capColumns : center.date<afterCenter.date ∧ afterCenter.date<guard.date
  sideRows : ∀ a ∈ pairs, guard.row<a.1.row ∧ a.1.row<center.row ∧ afterCenter.row<a.2.row
  sideColumns : ∀ a ∈ pairs, a.1.date<a.2.date ∧ a.2.date<center.date
  separated : pairs.Pairwise (fun a b => a.2.date<b.1.date)

private theorem pair_forces {s : Calendar} (g : FiveGroups s) (a : Pair s) (ha : a∈g.pairs) :
    ∃ t, a.1.date<t ∧ t≤a.2.date ∧ s.birth (s.source g.center.row)<t ∧
      t<g.center.row ∧ s.far g.center.key t := by
  obtain ⟨gp,pc,gq⟩ := g.sideRows a ha
  obtain ⟨pq,qf⟩ := g.sideColumns a ha
  obtain ⟨fg,gh⟩ := g.capColumns
  have gt := g.guard.dateBefore
  have cr := g.centerRows
  have oldF : g.center.date<a.1.row := by omega
  have oldG : g.afterCenter.date<g.center.row := by omega
  have diesP := increasing_pair a.1 g.center pc (by omega) oldF
  have diesX := increasing_pair g.center g.afterCenter cr fg oldG
  have surviveX := g.center.targetSurvives
  have surviveR := a.2.targetSurvives
  have lx : s.death a.1.key<s.death g.center.key := by omega
  have xr : s.death g.center.key<s.death a.2.key := by omega
  have leftLive := s.farLive a.1.farMark
  have pivotLive := s.farLive g.center.farMark
  have rightLive := s.farLive a.2.farMark
  have surviveL := a.1.targetSurvives
  have bornX := s.stackNesting (x := a.1.key) (y := g.center.key) (t := g.guard.row)
    (by omega) (by omega) (by omega) (by omega) lx
  have bornR := s.stackNesting (x := g.center.key) (y := a.2.key) (t := g.guard.row)
    (by omega) (by omega) (by omega) (by omega) xr
  have sourceP := a.1.sourceBirth
  have sourceX := g.center.sourceBirth
  have deathP := a.1.sourceDeath
  have deathX := g.center.sourceDeath
  have bornSource := s.stackNesting (x := s.source a.1.row) (y := s.source g.center.row) (t := g.guard.row)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨view⟩ := s.project lx xr (by omega : a.1.date≤g.center.date)
    leftLive.1 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨t,lo,hi,actual⟩ := view_switch view pq qf a.1.farMark a.2.farMark g.center.farMark
  exact ⟨t,lo,hi,by omega,by omega,actual⟩

/-- Pick one genuinely different date for each separated forcing interval.
The output remembers chronological order even if the witnessing near rows
in the two side groups were tied, reversed, or otherwise interleaved. -/
theorem distinct_dates {α : Type} (pairs : List α) (lo hi : α → Nat) (good : Nat → Prop)
    (ordered : pairs.Pairwise (fun a b => hi a<lo b))
    (one : ∀ a ∈ pairs, ∃ t, lo a<t ∧ t≤hi a ∧ good t) :
    ∃ ts : List Nat, ts.length=pairs.length ∧ ts.Pairwise (· < ·) ∧
      (∀ t ∈ ts, good t) ∧ ∀ t ∈ ts, ∃ a ∈ pairs, lo a<t ∧ t≤hi a := by
  induction pairs with
  | nil => exact ⟨[],rfl,.nil,by simp,by simp⟩
  | cons a as ih =>
    obtain ⟨hprev,horder⟩ := List.pairwise_cons.mp ordered
    obtain ⟨x,lo,hi,ok⟩ := one a List.mem_cons_self
    obtain ⟨ts,len,inc,all,hits⟩ := ih horder (fun b hb => one b (List.mem_cons_of_mem _ hb))
    refine ⟨x::ts,by simp [len], List.pairwise_cons.mpr ⟨?_,inc⟩,?_,?_⟩
    · intro t ht
      obtain ⟨b,hb,blo,_⟩ := hits t ht
      have := hprev b hb
      omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ok
      · exact all t ht
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨a,List.mem_cons_self,lo,hi⟩
      · obtain ⟨b,hb,blo,bhi⟩ := hits t ht
        exact ⟨b,List.mem_cons_of_mem _ hb,blo,bhi⟩

/-- Actual far contact dates strictly inside this cell's source lifetime.
`List.range` contains each date once, independently of the number of other
keys stamped on its row. -/
noncomputable def activity (s : Calendar) (e : Entry s) : List Nat := by
  classical
  exact (List.range e.row).filter (fun t => decide (s.birth (s.source e.row)<t ∧ s.far e.key t))

/-- The middle target receives at least as many distinct actual far contacts
in the open source lifetime as there are alternating column pairs. -/
theorem forced_far_count {s : Calendar} (g : FiveGroups s) :
    g.pairs.length ≤ (activity s g.center).length := by
  let good := fun t => s.birth (s.source g.center.row)<t ∧ t<g.center.row ∧ s.far g.center.key t
  obtain ⟨ts,len,sorted,all,_⟩ := distinct_dates g.pairs (·.1.date) (·.2.date)
    good g.separated (pair_forces g)
  have distinct : ts.Nodup := sorted.imp (fun h => Nat.ne_of_lt h)
  rw [← len]
  apply distinct.length_le_of_subset
  intro t ht
  obtain ⟨born,alive,actual⟩ := all t ht
  simpa [activity, born, alive] using actual

/-- In particular a calendar filtered by K individual FARs excludes the
five-group oscillator with K+1 pairs; just the center's filter suffices. -/
theorem relaxed_exclusion {s : Calendar} (g : FiveGroups s) (K : Nat)
    (pairs : g.pairs.length=K+1) (light : (activity s g.center).length≤K) : False := by
  have := forced_far_count g
  omega

end DequeOscillator
