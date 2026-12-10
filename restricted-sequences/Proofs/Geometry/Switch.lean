import Geometry.Release

/-! A fixed interval around a pivot, during an arbitrary sequence of exterior
record scans. Its two lists are stored from their own outside end towards
that pivot. Insertions and deletions outside the fixed interval only affect
its entering threshold. -/
namespace DequeSwitch
open DequeRelease

structure Window where
  left : List Key
  pivot : Key
  right : List Key
  deriving DecidableEq, Repr

inductive Side | near | far deriving DecidableEq, Repr

structure Row where
  side : Side
  stamp : Int
  bound : Int
  deriving DecidableEq, Repr

def Window.flip (w : Window) : Window := ⟨w.right, w.pivot, w.left⟩
def Window.keys (w : Window) : List Key := w.left ++ w.pivot :: w.right.reverse

private def nearStep (w : Window) (s b : Int) : Window :=
  let t := exitBound b w.left
  ⟨paint s b w.left, if t < w.pivot.height then {w.pivot with height := s} else w.pivot,
    (paint s (max t w.pivot.height) w.right.reverse).reverse⟩

def step (w : Window) (r : Row) : Window :=
  match r.side with
  | .near => nearStep w r.stamp r.bound
  | .far => (nearStep w.flip r.stamp r.bound).flip

@[simp] theorem flip_flip (w : Window) : w.flip.flip = w := rfl
@[simp] theorem flip_keys (w : Window) : w.flip.keys = w.keys.reverse := by
  simp [Window.flip, Window.keys, List.append_assoc]

private theorem nearStep_keys (w : Window) (s b : Int) :
    (nearStep w s b).keys = paint s b w.keys := by
  simp only [Window.keys, nearStep, List.reverse_reverse, scan_append, paint]
  split <;> rename_i h
  · simp [Int.max_eq_right (Int.le_of_lt h)]
  · simp [Int.max_eq_left (Int.not_lt.mp h)]

/-- Exact equality with the full physical scan, including all skipped and
selected keys and all identities, for both directions. -/
theorem step_keys (w : Window) (r : Row) : (step w r).keys =
    match r.side with
    | .near => paint r.stamp r.bound w.keys
    | .far => (paint r.stamp r.bound w.keys.reverse).reverse := by
  cases r with | mk d s b => cases d <;> simp [step, nearStep_keys]

/-- A scan enters this segment already carrying threshold `b`. It hits
some member exactly when one of the old heights clears that threshold. -/
def Clears (b : Int) (xs : List Key) : Prop := ∃ k ∈ xs, b < k.height

def Holds (t : Int) (xs : List Key) : Prop := ∃ k ∈ xs, t ≤ k.height

private theorem holds_reverse (t : Int) (xs : List Key) : Holds t xs.reverse ↔ Holds t xs := by
  simp [Holds]

private theorem paint_holds (s b t : Int) (xs : List Key) (ht : t ≤ s) :
    Holds t xs → Holds t (paint s b xs) := by
  induction xs generalizing b with
  | nil => simp [Holds]
  | cons x xs ih =>
    rintro ⟨k,hk,hv⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · simp only [paint]; split
      · exact ⟨_, List.mem_cons_self, ht⟩
      · exact ⟨_, List.mem_cons_self, hv⟩
    · simp only [paint]; split <;>
        obtain ⟨z,hz,hd⟩ := ih _ ⟨k,hk,hv⟩ <;>
        exact ⟨z, List.mem_cons.mpr (Or.inr hz), hd⟩

private theorem paint_hits (s b : Int) (xs : List Key) (h : Clears b xs) :
    Holds s (paint s b xs) := by
  induction xs generalizing b with
  | nil => simp [Clears] at h
  | cons x xs ih =>
    simp only [paint]; split
    · exact ⟨_, List.mem_cons_self, Int.le_refl _⟩
    · next fail =>
      obtain ⟨k,hk,hv⟩ := h
      rcases List.mem_cons.mp hk with rfl | hk
      · exact False.elim (fail hv)
      · obtain ⟨z,hz,hd⟩ := ih _ ⟨k,hk,hv⟩
        exact ⟨z, List.mem_cons.mpr (Or.inr hz), hd⟩

def pivotHit (w : Window) (r : Row) : Prop :=
  exitBound r.bound (match r.side with | .near => w.left | .far => w.right) < w.pivot.height

instance (w : Window) (r : Row) : Decidable (pivotHit w r) := by
  unfold pivotHit
  infer_instance

def leftHit (w : Window) (r : Row) : Prop := match r.side with
  | .near => Clears r.bound w.left
  | .far => Clears (max (exitBound r.bound w.right) w.pivot.height) w.left.reverse

def rightHit (w : Window) (r : Row) : Prop := match r.side with
  | .far => Clears r.bound w.right
  | .near => Clears (max (exitBound r.bound w.left) w.pivot.height) w.right.reverse

private theorem held_no_hit {b : Int} {w : Window} (hold : Holds w.pivot.height w.left) :
    ¬ exitBound b w.left < w.pivot.height := by
  intro hit
  obtain ⟨k,hk,hv⟩ := hold
  have := ((threshold_qualification _ _ _).mp hit).2 k hk
  omega

private theorem pivot_height (w : Window) (r : Row) : (step w r).pivot.height =
    if pivotHit w r then r.stamp else w.pivot.height := by
  cases r with | mk d s b =>
    cases d
    · by_cases h : exitBound b w.left < w.pivot.height <;> simp [step, nearStep, pivotHit, h]
    · by_cases h : exitBound b w.right < w.pivot.height <;> simp [step, nearStep, Window.flip, pivotHit, h]

private theorem holds_step (w : Window) (r : Row) (t : Int) (ht : t ≤ r.stamp) :
    (Holds t w.left → Holds t (step w r).left) ∧
    (Holds t w.right → Holds t (step w r).right) := by
  cases r with | mk d s b =>
    cases d <;> dsimp [step, nearStep, Window.flip] <;>
      simp only [holds_reverse] <;> constructor <;> intro h
    · exact paint_holds _ _ _ _ ht h
    · exact paint_holds _ _ _ _ ht ((holds_reverse _ _).2 h)
    · exact paint_holds _ _ _ _ ht ((holds_reverse _ _).2 h)
    · exact paint_holds _ _ _ _ ht h

private theorem hit_holds (w : Window) (r : Row) :
    (leftHit w r → Holds r.stamp (step w r).left) ∧
    (rightHit w r → Holds r.stamp (step w r).right) := by
  cases r with | mk d s b =>
    cases d <;> dsimp [step, nearStep, Window.flip, leftHit, rightHit] <;>
      simp only [holds_reverse] <;> exact ⟨paint_hits _ _ _, paint_hits _ _ _⟩

/-- On a genuine row the new stamp exceeds every old height on the permanent
interval. Its entering threshold is unrestricted. -/
def Fresh (w : Window) (r : Row) : Prop := Below r.stamp w.keys
private theorem pivot_lt {w : Window} {r : Row} (fresh : Fresh w r) : w.pivot.height < r.stamp :=
  fresh _ (by simp [Window.keys])

private theorem holds_weaken {t u : Int} {xs : List Key} (h : t ≤ u) : Holds u xs → Holds t xs := by
  rintro ⟨k,hk,hv⟩
  exact ⟨k,hk,Int.le_trans h hv⟩

private theorem new_pivot_le {w : Window} {r : Row} (fresh : Fresh w r) :
    (step w r).pivot.height ≤ r.stamp := by
  rw [pivot_height]; split <;> have := pivot_lt fresh <;> omega

def Sealed (w : Window) : Prop := Holds w.pivot.height w.left ∧ Holds w.pivot.height w.right

private theorem paint_skips {s b : Int} (xs : List Key) (noHit : ¬ Clears b xs) :
    paint s b xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : ¬ b < x.height := fun h => noHit ⟨x, List.mem_cons_self, h⟩
    have rest : ¬ Clears b xs := fun ⟨k,hk,h⟩ => noHit ⟨k,List.mem_cons.mpr (Or.inr hk),h⟩
    simp [paint, hx, ih rest]

/-- Literal flank membership: the external threshold clears an old flank
height exactly when that flank contains a new record stamp after painting. -/
theorem clears_iff_painted (s b : Int) (xs : List Key) (fresh : Below s xs) :
    Clears b xs ↔ Holds s (paint s b xs) := by
  refine ⟨paint_hits s b xs, ?_⟩
  intro hit
  apply Classical.byContradiction
  intro skip
  rw [paint_skips xs skip] at hit
  obtain ⟨k,hk,h⟩ := hit
  have := fresh k hk
  omega

theorem pivotHit_iff_painted (w : Window) (r : Row) (fresh : Fresh w r) :
    pivotHit w r ↔ (step w r).pivot.height = r.stamp := by
  rw [pivot_height]
  have h := pivot_lt fresh
  by_cases p : pivotHit w r <;> simp [p] <;> omega

/-- A single co-stamp across the pivot seals it, even if the pivot itself
was also selected. -/
theorem co_stamp_seals {w : Window} {r : Row} (fresh : Fresh w r)
    (l : leftHit w r) (f : rightHit w r) : Sealed (step w r) :=
  ⟨holds_weaken (new_pivot_le fresh) ((hit_holds w r).1 l),
   holds_weaken (new_pivot_le fresh) ((hit_holds w r).2 f)⟩

private theorem sealed_skip {w : Window} (r : Row) (h : Sealed w) : ¬ pivotHit w r := by
  cases r with | mk d s b =>
    cases d
    · exact held_no_hit h.1
    · exact held_no_hit (w := w.flip) h.2

private theorem sealed_step {w : Window} {r : Row} (fresh : Fresh w r) (h : Sealed w) :
    Sealed (step w r) := by
  unfold Sealed
  simp only [pivot_height, sealed_skip r h, ↓reduceIte]
  have p := holds_step w r _ (Int.le_of_lt (pivot_lt fresh))
  exact ⟨p.1 h.1,p.2 h.2⟩

def run (w : Window) : List Row → Window
  | [] => w
  | r :: rs => run (step w r) rs

def Legal (w : Window) : List Row → Prop
  | [] => True
  | r :: rs => Fresh w r ∧ Legal (step w r) rs

def During (hit : Window → Row → Prop) (w : Window) : List Row → Prop
  | [] => False
  | r :: rs => hit w r ∨ During hit (step w r) rs

/-- Once two surviving flanks dominate the pivot, no later scan from either
end, under any threshold, can make the next contact. -/
theorem sealed_forever (w : Window) (rs : List Row) (hs : Sealed w) (legal : Legal w rs) :
    Sealed (run w rs) ∧ ¬ During pivotHit w rs := by
  induction rs generalizing w with
  | nil => exact ⟨hs,id⟩
  | cons r rs ih =>
    obtain ⟨done,quiet⟩ := ih _ (sealed_step legal.1 hs) legal.2
    exact ⟨done, fun seen => seen.elim (sealed_skip r hs) quiet⟩

def farPivot (w : Window) (r : Row) : Prop := r.side = .far ∧ pivotHit w r

private theorem blocked_step {w : Window} {r : Row} (fresh : Fresh w r)
    (left : Holds w.pivot.height w.left) (quiet : ¬ farPivot w r) :
    Holds (step w r).pivot.height (step w r).left := by
  have miss : ¬ pivotHit w r := by
    cases r with | mk d s b =>
      cases d
      · exact held_no_hit left
      · exact fun hit => quiet ⟨rfl,hit⟩
  simp only [pivot_height, miss, ↓reduceIte]
  exact (holds_step w r _ (Int.le_of_lt (pivot_lt fresh))).1 left

private theorem quiet_seals (w : Window) (rs : List Row) (legal : Legal w rs)
    (left : Holds w.pivot.height w.left) (quiet : ¬ During farPivot w rs)
    (hit : During rightHit w rs) : Sealed (run w rs) := by
  induction rs generalizing w with
  | nil => exact False.elim hit
  | cons r rs ih =>
    have next := blocked_step legal.1 left (fun h => quiet (Or.inl h))
    rcases hit with hit | later
    · apply (sealed_forever _ _ _ legal.2).1
      exact ⟨next, holds_weaken (new_pivot_le legal.1) ((hit_holds w r).2 hit)⟩
    · exact ih _ legal.2 next (fun h => quiet (Or.inr h)) later

/-- Three-permanent-key switch. Take the whole unedited interval between
its two fixed witnesses; arbitrary other keys can lie on either side of the
pivot. After any scan p touching its left portion, a subsequent scan q
of its right portion together with any strictly later pivot contact forces
an actual far-to-pivot hit strictly after p and no later than q (take
`through` to end at q). The witness rows p and q may scan from either end.
Reflecting the fixed interval gives the symmetric near-to-pivot conclusion. -/
theorem permanent_switch (w : Window) (p : Row) (through later : List Row)
    (fresh : Fresh w p) (left : leftHit w p) (lp : Legal (step w p) through)
    (right : During rightHit (step w p) through)
    (ll : Legal (run (step w p) through) later)
    (future : During pivotHit (run (step w p) through) later) :
    During farPivot (step w p) through := by
  apply Classical.byContradiction
  intro quiet
  have blocked := holds_weaken (new_pivot_le fresh) ((hit_holds w p).1 left)
  have closed := quiet_seals _ _ lp blocked quiet right
  exact (sealed_forever _ _ closed ll).2 future

/-- A co-stamp on opposite sides is impossible if the pivot will be touched
before either side leaves this fixed interval. -/
theorem forbidden_co_stamp {w : Window} {r : Row} {later : List Row}
    (fresh : Fresh w r) (legal : Legal (step w r) later)
    (future : During pivotHit (step w r) later) : ¬ (leftHit w r ∧ rightHit w r) := by
  rintro ⟨l,h⟩
  exact (sealed_forever _ _ (co_stamp_seals fresh l h) legal).2 future

/-- In scanning order any stable interval in a larger list undergoes
precisely its own scan with the exit threshold of the omitted prefix.
Use `w.flip` for the far-to-near scanning order. -/
theorem embed_window (front back : List Key) (w : Window) (s b : Int) :
    paint s b (front ++ (w.keys ++ back)) =
      paint s b front ++ ((step w ⟨.near,s,exitBound b front⟩).keys ++
        paint s (exitBound (exitBound b front) w.keys) back) := by
  rw [scan_append, scan_append, step_keys]

private theorem first_in (h : Window → Row → Prop) (w : Window) (rs : List Row)
    (yes : During h w rs) : ∃ pre r post, rs = pre ++ r :: post ∧
      ¬ During h w pre ∧ h (run w pre) r := by
  classical
  induction rs generalizing w with
  | nil => exact False.elim yes
  | cons r rs ih =>
    by_cases now : h w r
    · exact ⟨[],r,rs,rfl,id,now⟩
    · obtain ⟨pre,q,post,he,hn,hq⟩ := ih _ (yes.resolve_left now)
      exact ⟨r :: pre,q,post,by simp [he], fun h => h.elim now hn, hq⟩

/-- Decomposes the actual interval immediately before its first required far
contact and identifies that row by strict threshold qualification. -/
theorem first_far_switch (w : Window) (p : Row) (through later : List Row)
    (fresh : Fresh w p) (left : leftHit w p) (lp : Legal (step w p) through)
    (right : During rightHit (step w p) through)
    (ll : Legal (run (step w p) through) later)
    (future : During pivotHit (run (step w p) through) later) :
    ∃ pre r post, through = pre ++ r :: post ∧ ¬ During farPivot (step w p) pre ∧
      r.side = .far ∧ exitBound r.bound (run (step w p) pre).right < (run (step w p) pre).pivot.height := by
  obtain ⟨pre,r,post,he,hn,dir,hit⟩ := first_in farPivot (step w p) through
    (permanent_switch w p through later fresh left lp right ll future)
  exact ⟨pre,r,post,he,hn,dir,by simpa [pivotHit,dir] using hit⟩

def Row.flip (r : Row) : Row :=
  {r with side := match r.side with | .near => .far | .far => .near}

@[simp] theorem step_flip (w : Window) (r : Row) : step w.flip r.flip = (step w r).flip := by
  cases r with | mk d s b => cases d <;> rfl

@[simp] theorem fresh_flip (w : Window) (r : Row) : Fresh w.flip r.flip ↔ Fresh w r := by
  simp [Fresh, Row.flip, Below]

@[simp] theorem pivotHit_flip (w : Window) (r : Row) : pivotHit w.flip r.flip ↔ pivotHit w r := by
  cases r with | mk d s b => cases d <;> rfl

@[simp] theorem leftHit_flip (w : Window) (r : Row) : leftHit w.flip r.flip ↔ rightHit w r := by
  cases r with | mk d s b => cases d <;> rfl

@[simp] theorem rightHit_flip (w : Window) (r : Row) : rightHit w.flip r.flip ↔ leftHit w r := by
  cases r with | mk d s b => cases d <;> rfl

def nearPivot (w : Window) (r : Row) : Prop := r.side = .near ∧ pivotHit w r
@[simp] theorem farPivot_flip (w : Window) (r : Row) : farPivot w.flip r.flip ↔ nearPivot w r := by
  cases r with | mk d s b => cases d <;> simp [farPivot, nearPivot, Row.flip, pivotHit, Window.flip]

@[simp] theorem run_flip (w : Window) (rs : List Row) : run w.flip (rs.map Row.flip) = (run w rs).flip := by
  induction rs generalizing w with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, run, step_flip, ih]

@[simp] theorem legal_flip (w : Window) (rs : List Row) : Legal w.flip (rs.map Row.flip) ↔ Legal w rs := by
  induction rs generalizing w with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, Legal, fresh_flip, step_flip, ih]

private theorem during_flip (h k : Window → Row → Prop)
    (pair : ∀ w r, h w.flip r.flip ↔ k w r) (w : Window) (rs : List Row) :
    During h w.flip (rs.map Row.flip) ↔ During k w rs := by
  induction rs generalizing w with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, During, pair, step_flip, ih]

/-- The reverse transition forces a near scan on the pivot. -/
theorem permanent_switch_reverse (w : Window) (p : Row) (through later : List Row)
    (fresh : Fresh w p) (right : rightHit w p) (lp : Legal (step w p) through)
    (left : During leftHit (step w p) through)
    (ll : Legal (run (step w p) through) later)
    (future : During pivotHit (run (step w p) through) later) :
    During nearPivot (step w p) through := by
  have h := permanent_switch w.flip p.flip (through.map Row.flip) (later.map Row.flip)
    ((fresh_flip _ _).2 fresh) ((leftHit_flip _ _).2 right) (by simpa using lp)
    (by simpa using (during_flip _ _ rightHit_flip _ _).2 left) (by simpa using ll)
    (by simpa using (during_flip _ _ pivotHit_flip _ _).2 future)
  rw [step_flip] at h
  exact (during_flip _ _ farPivot_flip _ _).1 h

end DequeSwitch
