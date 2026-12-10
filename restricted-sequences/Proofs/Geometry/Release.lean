import Heights.Cartesian

/-! The physical return barrier in the actual strict-record height model.
    The state keeps the complete list of keys *before* a distinguished target,
    in true near-to-far order. On a far scan that spares the target, the
    threshold handed to this list is at least the target height. On a near pop
    the target is hit iff every key in this list was strictly lower than it.
    The two record scans below preserve all key identities. -/
namespace DequeRelease

structure Key where
  id : Nat
  height : Int
  deriving DecidableEq, Repr

def paint (fresh bound : Int) : List Key → List Key
  | [] => []
  | x :: xs =>
    if bound < x.height then {x with height := fresh} :: paint fresh x.height xs
    else x :: paint fresh bound xs

theorem paint_heights (fresh bound : Int) (xs : List Key) :
    (paint fresh bound xs).map Key.height =
      DequeHeights.scanFrom fresh bound (xs.map Key.height) := by
  induction xs generalizing bound with
  | nil => rfl
  | cons x xs ih =>
    simp only [paint, List.map_cons, DequeHeights.scanFrom]
    split <;> simp [ih]

theorem paint_ids (fresh bound : Int) (xs : List Key) :
    (paint fresh bound xs).map Key.id = xs.map Key.id := by
  induction xs generalizing bound with
  | nil => rfl
  | cons x xs ih => simp only [paint]; split <;> simp [ih]

def exitBound (bound : Int) : List Key → Int
  | [] => bound
  | x :: xs => exitBound (max bound x.height) xs

theorem scan_append (fresh bound : Int) (xs ys : List Key) :
    paint fresh bound (xs ++ ys) = paint fresh bound xs ++ paint fresh (exitBound bound xs) ys := by
  induction xs generalizing bound with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, paint, exitBound]
    split
    · next h => simp [Int.max_eq_right (Int.le_of_lt h), ih]
    · next h => simp [Int.max_eq_left (Int.not_lt.mp h), ih]

def Below (t : Int) (xs : List Key) : Prop := ∀ x ∈ xs, x.height < t

/-- A near pop first reaches the target iff it clears every nearer height.
    This includes the empty prefix, in which case the target is its source. -/
abbrev Reaches := Below

theorem threshold_qualification (bound stamp : Int) (xs : List Key) :
    exitBound bound xs < stamp ↔ bound < stamp ∧ Below stamp xs := by
  induction xs generalizing bound with
  | nil => simp [exitBound, Below]
  | cons x xs ih =>
    simp only [exitBound, ih, Int.max_lt, Below, List.mem_cons]
    constructor
    · rintro ⟨⟨hb,hx⟩,ht⟩
      exact ⟨hb, fun y hy => hy.elim (fun h => h ▸ hx) (ht y)⟩
    · rintro ⟨hb,h⟩
      exact ⟨⟨hb,h _ (Or.inl rfl)⟩,fun y hy => h y (Or.inr hy)⟩

theorem paint_low_prefix (fresh bound t : Int) (core left : List Key)
    (hb : t ≤ bound) (hc : Below t core) :
    paint fresh bound (core ++ left) = core ++ paint fresh bound left := by
  induction core with
  | nil => rfl
  | cons x xs ih =>
    have hx := hc x (by simp)
    have rest : Below t xs := fun y hy => hc y (by simp [hy])
    simp [paint, show ¬ bound < x.height by omega, ih rest]

/-- The deeper fixed keys are exactly the keys strictly between the two
    consecutive hits on the initiating row. In the shielded case there is at
    least one extra key and the deepest extra key blocks a near scan. -/
inductive Frame (stamp : Int) (core : List Key) : List Key → Prop
  | clear : Frame stamp core core
  | shield (outer : List Key) (guard : Key) (hg : stamp ≤ guard.height) :
      Frame stamp core (outer ++ guard :: core)

theorem prepend_frame {stamp : Int} {core xs : List Key} (x : Key)
    (frame : Frame stamp core xs) (fresh : stamp ≤ x.height) :
    Frame stamp core (x :: xs) := by
  cases frame with
  | clear => exact Frame.shield [] x fresh
  | shield outer guard hg => exact Frame.shield (x :: outer) guard hg

private theorem paint_shield (fresh bound stamp : Int) (outer core : List Key)
    (guard : Key) (hg : stamp ≤ guard.height) (hf : stamp ≤ fresh)
    (hc : Below stamp core) :
    ∃ outer' guard', stamp ≤ guard'.height ∧
      paint fresh bound (outer ++ guard :: core) = outer' ++ guard' :: core := by
  induction outer generalizing bound with
  | nil =>
    simp only [List.nil_append, paint]
    split
    · refine ⟨[], {guard with height := fresh}, hf, ?_⟩
      simpa [paint] using paint_low_prefix fresh guard.height stamp core [] hg hc
    · next h =>
      refine ⟨[], guard, hg, ?_⟩
      have hb : stamp ≤ bound := by omega
      simpa [paint] using paint_low_prefix fresh bound stamp core [] hb hc
  | cons x outer ih =>
    simp only [List.cons_append, paint]
    split
    · obtain ⟨l,g,hg',he⟩ := ih x.height
      exact ⟨{x with height := fresh} :: l, g, hg', by simp [he]⟩
    · obtain ⟨l,g,hg',he⟩ := ih bound
      exact ⟨x :: l, g, hg', by simp [he]⟩

/-- The physical operations prior to the next contact of the target. Fresh
    timestamps are only required to dominate the original stamp here; strict
    global freshness of true update dates implies this weaker requirement. -/
inductive WithoutTouch (stamp : Int) : List Key → List Key → Prop
  | push (x : Key) (xs : List Key) (hf : stamp ≤ x.height) :
      WithoutTouch stamp xs (x :: xs)
  | near (x : Key) (xs : List Key) (fresh : Int)
      (hf : stamp ≤ fresh) (skip : ¬ Reaches stamp (x :: xs)) :
      WithoutTouch stamp (x :: xs) (paint fresh x.height xs)
  | far (xs : List Key) (fresh bound : Int) (hf : stamp ≤ fresh) (hb : stamp ≤ bound) :
      WithoutTouch stamp xs (paint fresh bound xs.reverse).reverse

/-- Literal full far scan, written in its scanning order, when it skips the
    target. The old maximum of the omitted far suffix supplies exactly the
    threshold in the projected far step. -/
theorem project_far (fresh incoming : Int) (outside nearer : List Key)
    (target : Key) (hf : target.height ≤ fresh)
    (spared : ¬ exitBound incoming outside < target.height) :
    let b := exitBound incoming outside
    paint fresh incoming (outside ++ target :: nearer.reverse) =
        paint fresh incoming outside ++ target :: paint fresh b nearer.reverse ∧
      WithoutTouch target.height nearer (paint fresh b nearer.reverse).reverse := by
  dsimp only
  rw [scan_append]
  exact ⟨by simp [paint, spared], WithoutTouch.far nearer fresh _ hf (Int.not_lt.mp spared)⟩

/-- Literal near pop with source x. Its residual nearer part has the height
    profile of the physical pop, and its target is skipped exactly at the
    threshold tested by the projected step. -/
theorem project_near (fresh : Int) (x target : Key) (nearer outside : List Key)
    (hf : target.height ≤ fresh)
    (spared : ¬ exitBound x.height nearer < target.height) :
    paint fresh x.height (nearer ++ target :: outside) =
        paint fresh x.height nearer ++ target :: paint fresh (exitBound x.height nearer) outside ∧
      WithoutTouch target.height (x :: nearer) (paint fresh x.height nearer) := by
  rw [scan_append]
  refine ⟨by simp [paint, spared], WithoutTouch.near x nearer fresh hf ?_⟩
  intro h
  apply spared
  exact (threshold_qualification _ _ _).2 ⟨h _ (by simp), fun y hy => h _ (by simp [hy])⟩

private theorem far_preserves {stamp fresh bound : Int} {core xs : List Key}
    (hf : stamp ≤ fresh) (hb : stamp ≤ bound) (hc : Below stamp core)
    (frame : Frame stamp core xs) :
    Frame stamp core (paint fresh bound xs.reverse).reverse := by
  have hrev : Below stamp core.reverse := fun x hx => hc x (by simpa using hx)
  cases frame with
  | clear =>
    have he := paint_low_prefix fresh bound stamp core.reverse [] hb hrev
    simp only [List.append_nil, paint] at he
    rw [he, List.reverse_reverse]
    exact Frame.clear
  | shield outer guard hg =>
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [paint_low_prefix fresh bound stamp core.reverse (guard :: outer.reverse) hb hrev]
    simp only [paint]
    split
    · simpa [List.reverse_append, List.reverse_cons, List.append_assoc]
        using Frame.shield (core := core) (paint fresh guard.height outer.reverse).reverse
          {guard with height := fresh} hf
    · simpa [List.reverse_append, List.reverse_cons, List.append_assoc]
        using Frame.shield (core := core) (paint fresh bound outer.reverse).reverse guard hg

theorem frame_step {stamp : Int} {core xs ys : List Key} (hc : Below stamp core)
    (frame : Frame stamp core xs) (step : WithoutTouch stamp xs ys) :
    Frame stamp core ys := by
  cases step with
  | push x xs hf => exact prepend_frame x frame hf
  | far xs f b hf hb => exact far_preserves hf hb hc frame
  | near x xs fresh hf skip =>
    generalize hi : x :: xs = l at frame
    cases frame with
    | clear => exact False.elim (skip (hi ▸ hc))
    | shield outer guard hg =>
      cases outer with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hi
        rcases hi with ⟨rfl,rfl⟩
        have he := paint_low_prefix fresh x.height stamp xs [] hg hc
        simp only [paint, List.append_nil] at he
        rw [he]
        exact Frame.clear
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at hi
        rcases hi with ⟨rfl,rfl⟩
        obtain ⟨l,g,hg',he⟩ := paint_shield fresh x.height stamp as core guard hg hf hc
        rw [he]
        exact Frame.shield l g hg'

inductive Quiet (stamp : Int) : List Key → List Key → Prop
  | nil (xs : List Key) : Quiet stamp xs xs
  | cons {xs ys zs : List Key} (first : WithoutTouch stamp xs ys)
      (rest : Quiet stamp ys zs) : Quiet stamp xs zs

theorem next_near {stamp : Int} {core xs ys : List Key} (hc : Below stamp core)
    (frame : Frame stamp core xs) (history : Quiet stamp xs ys)
    (hit : Reaches stamp ys) : ys = core := by
  have close {a b : List Key} (hist : Quiet stamp a b) :
      Frame stamp core a → Frame stamp core b := by
    induction hist with
    | nil => exact id
    | cons first _ ih => exact fun current => ih (frame_step hc current first)
  cases close history frame with
  | clear => rfl
  | shield outer guard hg =>
    have lo := hit guard (by simp)
    omega

/-- At the next near contact the physical source is the first key after the
    old predecessor: either the head of the fixed interior, or the target
    itself if that interior was empty. Key identities are retained in full. -/
theorem next_source {stamp : Int} {core xs ys : List Key} (target : Key)
    (hc : Below stamp core) (frame : Frame stamp core xs)
    (history : Quiet stamp xs ys) (hit : Reaches stamp ys) :
    (ys ++ [target]).head? = (core ++ [target]).head? := by
  rw [next_near hc frame history hit]

/-- Strict qualification of a known record through an arbitrary leading
    segment, retaining the keys and exposing the precise entering threshold
    for the following segment. -/
private theorem expose (fresh bound : Int) (lead : List Key) (record : Key)
    (tail : List Key) (hb : bound < record.height) (hp : Below record.height lead) :
    paint fresh bound (lead ++ record :: tail) =
      paint fresh bound lead ++ {record with height := fresh} :: paint fresh record.height tail := by
  induction lead generalizing bound with
  | nil => simp [paint, hb]
  | cons x xs ih =>
    have hx := hp x (by simp)
    have hxs : Below record.height xs := fun y hy => hp y (by simp [hy])
    simp only [List.cons_append, paint]
    split <;> simp [ih _ hx hxs, ih _ hb hxs]

private theorem consecutive_tail (fresh : Int) (pred target : Key) (core far : List Key)
    (hskip : ∀ x ∈ core, x.height ≤ pred.height) (ht : pred.height < target.height) :
    paint fresh pred.height (core ++ target :: far) =
      core ++ {target with height := fresh} :: paint fresh target.height far := by
  induction core with
  | nil => simp [paint, ht]
  | cons x xs ih =>
    have hx := hskip x (by simp)
    have hxs : ∀ y ∈ xs, y.height ≤ pred.height := fun y hy => hskip y (by simp [hy])
    simp [paint, show ¬ pred.height < x.height by omega, ih hxs]

/-- Initial state at an ordinary near pop with consecutive selected keys
    pred,target, when pred survives the pop. The old true source has height
    bound and is removed. This equality identifies the entire residual
    physical state, including the co-stamped target and all core identities. -/
theorem after_surviving_predecessor (fresh bound : Int) (lead core far : List Key)
    (pred target : Key) (hb : bound < pred.height) (hp : Below pred.height lead)
    (hs : ∀ x ∈ core, x.height ≤ pred.height) (ht : pred.height < target.height) :
    paint fresh bound (lead ++ pred :: (core ++ target :: far)) =
      paint fresh bound lead ++ {pred with height := fresh} ::
        (core ++ {target with height := fresh} :: paint fresh target.height far) := by
  rw [expose _ _ _ _ _ hb hp, consecutive_tail _ _ _ _ _ hs ht]

/-- Initial state when the predecessor was the popped source itself. -/
theorem after_source_predecessor (fresh : Int) (core far : List Key) (pred target : Key)
    (hs : ∀ x ∈ core, x.height ≤ pred.height) (ht : pred.height < target.height) :
    paint fresh pred.height (core ++ target :: far) =
      core ++ {target with height := fresh} :: paint fresh target.height far :=
  consecutive_tail _ _ _ _ _ hs ht

theorem physical_return (fresh : Int) (core nearer later : List Key) (pred target : Key)
    (hf : pred.height < fresh) (hs : ∀ x ∈ core, x.height ≤ pred.height)
    (start : nearer = core ∨ ∃ lead : List Key,
      nearer = lead ++ {pred with height := fresh} :: core)
    (history : Quiet fresh nearer later) (next : Reaches fresh later) :
    later = core ∧ (later ++ [target]).head? = (core ++ [target]).head? := by
  have hc : Below fresh core := fun x hx => Int.lt_of_le_of_lt (hs x hx) hf
  have frame : Frame fresh core nearer := by
    rcases start with h | ⟨lead,h⟩
    · rw [h]; exact Frame.clear
    · rw [h]; exact Frame.shield lead _ (Int.le_refl _)
  exact ⟨next_near hc frame history next, next_source target hc frame history next⟩

end DequeRelease
