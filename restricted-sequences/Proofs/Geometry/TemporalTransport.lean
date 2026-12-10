import Std

/-! Finite directed contacts on one physical arm of a normalized deque.

An occurrence is one position of a genuine near row. Its optional previous
and next occurrences exist just when the immediately adjacent actual contact
to that physical key is also a near contact. The physical hypotheses here
are separate from the finite transport calculus: strict old dates on a row,
the identity of the earlier near terminal immediately after an old key, and
the time of a returning contact as the death of its predecessor's parent.
The latter two geometry statements are proved on literal protected intervals
in Geometry.TerminalSuccessor and Geometry.Release. This module does not
postulate the P/S maps or any triangle/coverage conclusions. -/

namespace DequeTransport

structure Slot where
  row : Nat
  pos : Nat
  deriving DecidableEq, Repr

def Slot.after (s : Slot) (d : Nat) : Slot := ⟨s.row,s.pos+d⟩

structure Trace where
  rowCount : Nat
  width : Nat → Nat
  key : Slot → Nat
  previous : Slot → Option Slot
  next : Slot → Option Slot
  /-- The true death of a key's stack parent, with any default off its domain. -/
  release : Nat → Nat
  /-- Two recorded occurrences are genuine, consecutive, and on the same key. -/
  inverse : ∀ a b, next a = some b ↔ previous b = some a
  ordered : ∀ a b, next a = some b → a.row < b.row
  matching : ∀ a b, next a = some b → key a = key b
  next_valid : ∀ a b, next a = some b → b.row < rowCount ∧ b.pos < width b.row
  prev_valid : ∀ a b, previous b = some a → a.row < rowCount ∧ a.pos < width a.row
  /-- The full near scan contains each physical key at most once. -/
  unique_key : ∀ a b, a.row = b.row → a.pos < width a.row → b.pos < width b.row →
    key a = key b → a = b
  /-- The old strict record heights cannot repeat on one receiving row. -/
  unique_old : ∀ a b x y, previous a=some x → previous b=some y → a.row=b.row →
    x.row=y.row → a=b
  /-- If W has an earlier near stamp and a record follows W, the latter is
  the earlier row's terminal. -/
  next_terminal : ∀ a x, previous a=some x → a.pos+1 < width a.row →
    key (a.after 1) = key ⟨x.row,width x.row-1⟩
  /-- Return of the record immediately after position `i` on its old row. -/
  parent_release : ∀ a b, next (a.after 1) = some b → b.row=release (key a)

namespace Trace

def valid (T : Trace) (s : Slot) : Prop := s.row<T.rowCount ∧ s.pos<T.width s.row

def nonterminal (T : Trace) (s : Slot) : Prop := s.pos+1<T.width s.row

def edge (T : Trace) (s : Slot) : Prop := T.valid s ∧ T.nonterminal s ∧ (T.previous s).isSome

def terminal (T : Trace) (r : Nat) : Nat := T.key ⟨r,T.width r-1⟩

def G (T : Trace) (r : Nat) : Nat := T.release (T.terminal r)

/-- The oriented edge of the chronological time graph supplied by this old
key occurrence, when its old stamp was on another genuine near row. -/
def coords (T : Trace) (s : Slot) : Option (Nat × Nat) :=
  (T.previous s).map (fun a => (a.row,s.row))

/-- From one old occurrence, follow the next actual contact of the record `d`
positions further on the same row if that contact is a nonterminal near one. -/
def jump (T : Trace) (d : Nat) (s : Slot) : Option Slot :=
  if s.pos+d < T.width s.row then
    (T.next (s.after d)).bind (fun b => if b.pos+1<T.width b.row then some b else none)
  else none

abbrev P (T : Trace) := T.jump 1
abbrev S (T : Trace) := T.jump 2

theorem jump_spec (T : Trace) (d : Nat) (s b : Slot) :
    T.jump d s=some b ↔ s.pos+d < T.width s.row ∧ T.next (s.after d)=some b ∧ T.nonterminal b := by
  unfold jump nonterminal
  by_cases hx : s.pos+d < T.width s.row
  · simp only [hx, ↓reduceIte, true_and]
    cases hn : T.next (s.after d) with
    | none => simp
    | some c =>
      by_cases hc : c.pos+1<T.width c.row
      · simp only [Option.bind_some,hc,↓reduceIte,Option.some.injEq]
        constructor
        · intro h; subst b; exact ⟨rfl,hc⟩
        · exact fun h => h.1
      · by_cases he : c=b
        · subst b; simp [hc]
        · simp [hc,he]
  · simp [hx]

theorem jump_properties (T : Trace) {d : Nat} {s b : Slot} (h : T.jump d s=some b) :
    T.edge b ∧ T.previous b=some (s.after d) ∧ T.coords b = some (s.row,b.row) ∧
    s.row<b.row ∧ T.key b=T.key (s.after d) := by
  obtain ⟨_,hn,hnt⟩ := (T.jump_spec ..).1 h
  have hp := (T.inverse _ _).1 hn
  refine ⟨⟨T.next_valid _ _ hn,hnt,by simp [hp]⟩, hp, ?_,T.ordered (s.after d) b hn,(T.matching (s.after d) b hn).symm⟩
  simp [coords,hp,Slot.after]

theorem jump_injective (T : Trace) {d : Nat} {a b c : Slot}
    (ha : T.jump d a=some c) (hb : T.jump d b=some c) : a=b := by
  have h1 := (T.jump_properties ha).2.1
  have h2 := (T.jump_properties hb).2.1
  rw [h1] at h2
  cases a; cases b
  simp only [Option.some.injEq,Slot.after,Slot.mk.injEq] at h2
  simp [h2.1, Nat.add_right_cancel h2.2]

theorem coords_injective (T : Trace) {a b : Slot} {c : Nat×Nat}
    (ha : T.coords a=some c) (hb : T.coords b=some c) : a=b := by
  cases hy : T.previous a with
  | none => simp [coords,hy] at ha
  | some x =>
    cases hz : T.previous b with
    | none => simp [coords,hz] at hb
    | some y =>
      have pa : (x.row,a.row)=c := by simpa [coords,hy] using ha
      have pb : (y.row,b.row)=c := by simpa [coords,hz] using hb
      obtain ⟨h1,h2⟩ := Prod.mk.inj (pa.trans pb.symm)
      exact T.unique_old a b x y hy hz h2 h1

private theorem double_after (a : Slot) : (a.after 1).after 1 = a.after 2 := by
  cases a; rfl

theorem p_head (T : Trace) {a b : Slot} (hop : T.P a=some b) : b.row=T.release (T.key a) :=
  T.parent_release a b ((T.jump_spec ..).1 hop).2.1

theorem s_head (T : Trace) {a b old : Slot} (hp : T.previous a=some old) (hop : T.S a=some b) :
    b.row=T.G old.row := by
  obtain ⟨hpos,hn,_⟩ := (T.jump_spec ..).1 hop
  rw [←double_after] at hn
  have up := T.parent_release (a.after 1) b hn
  rw [T.next_terminal a old hp (by omega)] at up
  exact up

/-- P's return from the row after an old key and S's return from the next
position terminate on the very same true row, giving a strict time triangle. -/
theorem chronological_triangle (T : Trace) {e a b c old : Slot} (prev : T.previous e=some old)
    (first : T.P e=some a) (second : T.P a=some b) (long : T.S e=some c) :
    T.coords a=some (e.row,a.row) ∧ T.coords b=some (a.row,T.G old.row) ∧
    T.coords c=some (e.row,T.G old.row) ∧ e.row<a.row ∧ a.row<T.G old.row := by
  have fp := T.jump_properties first
  have sp := T.jump_properties second
  have lp := T.jump_properties long
  have af : T.key a = T.terminal old.row := fp.2.2.2.2.trans
    (T.next_terminal e old prev ((T.jump_spec ..).1 first).1)
  have be : b.row=T.G old.row := (T.p_head second).trans (congrArg T.release af)
  have ce := T.s_head prev long
  exact ⟨fp.2.2.1,be ▸ sp.2.2.1,ce ▸ lp.2.2.1,fp.2.2.2.1,be ▸ sp.2.2.2.1⟩

theorem three_return (T : Trace) {e a b c : Slot}
    (one : T.P e=some a) (two : T.P a=some b) (three : T.P b=some c) : c.row=T.G e.row := by
  have ap := T.jump_properties one
  have bp := T.jump_properties two
  have parent : T.key b = T.terminal e.row := bp.2.2.2.2.trans
    (T.next_terminal a (e.after 1) ap.2.1 ((T.jump_spec ..).1 two).1)
  exact (T.p_head three).trans (congrArg T.release parent)

/-- Both orientations of the common two-coordinate shift. The formulas are
proved individually, even if the other route is absent. -/
theorem p_three_coords (T : Trace) {e a b c old : Slot} (prev : T.previous e=some old)
    (one : T.P e=some a) (two : T.P a=some b) (three : T.P b=some c) :
    T.coords c=some (T.G old.row,T.G e.row) := by
  have aProps := T.jump_properties one
  have bProps := T.jump_properties two
  have cProps := T.jump_properties three
  have aKey : T.key a=T.terminal old.row := aProps.2.2.2.2.trans
    (T.next_terminal e old prev ((T.jump_spec ..).1 one).1)
  have bKey : T.key b=T.terminal e.row := bProps.2.2.2.2.trans
    (T.next_terminal a (e.after 1) aProps.2.1 ((T.jump_spec ..).1 two).1)
  have bRow : b.row=T.G old.row := (T.p_head two).trans (congrArg T.release aKey)
  have cRow : c.row=T.G e.row := (T.p_head three).trans (congrArg T.release bKey)
  simpa [bRow,cRow] using cProps.2.2.1

theorem s_two_coords (T : Trace) {e a b old : Slot} (prev : T.previous e=some old)
    (one : T.S e=some a) (two : T.S a=some b) :
    T.coords b=some (T.G old.row,T.G e.row) := by
  have ap := T.jump_properties one
  have bp := T.jump_properties two
  have ar := T.s_head prev one
  have br := T.s_head ap.2.1 two
  simpa [ar,br,Slot.after] using bp.2.2.1

theorem common_shift (T : Trace) {e a b c a' b' old : Slot} (prev : T.previous e=some old)
    (one : T.P e=some a) (two : T.P a=some b) (three : T.P b=some c)
    (short : T.S e=some a') (twice : T.S a'=some b') : c=b' :=
  T.coords_injective (T.p_three_coords prev one two three) (T.s_two_coords prev short twice)

/-- The two genuine faces attached to a pair of chronological neighbors
share their middle short edge. The two exterior dates are fixed by the
source A=e.row and T=G(A), independent of the old occurrence on e. -/
theorem complementary_coordinates (T : Trace) {e a b c d f old : Slot} (prev : T.previous e=some old)
    (first : T.P e=some a) (shared : T.P a=some b) (long : T.S e=some c)
    (right : T.P b=some d) (far : T.S a=some f) :
    T.coords a=some (e.row,a.row) ∧ T.coords b=some (a.row,b.row) ∧
    T.coords c=some (e.row,b.row) ∧ T.coords d=some (b.row,T.G e.row) ∧
    T.coords f=some (a.row,T.G e.row) ∧ e.row<a.row ∧ a.row<b.row ∧ b.row<T.G e.row := by
  obtain ⟨qa,qb,qc,firstOrd,secondOrd⟩ := T.chronological_triangle prev first shared long
  obtain ⟨qb',qd,qf,_,lastOrd⟩ := T.chronological_triangle (T.jump_properties first).2.1 shared right far
  have bRow := (Prod.mk.inj (Option.some.inj (qb.symm.trans qb'))).2
  exact ⟨qa,qb',bRow ▸ qc,qd,qf,firstOrd,bRow ▸ secondOrd,lastOrd⟩


def rowSlots (T : Trace) (r : Nat) : List Slot := (List.range (T.width r)).map (Slot.mk r)

def slots (T : Trace) : List Slot := (List.range T.rowCount).flatMap T.rowSlots

@[simp] theorem mem_rowSlots (T : Trace) (r : Nat) (s : Slot) :
    s∈T.rowSlots r ↔ s.row=r ∧ s.pos<T.width r := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    exact ⟨rfl,List.mem_range.mp hp⟩
  · rintro ⟨hrow,hpos⟩
    exact List.mem_map.mpr ⟨s.pos,List.mem_range.mpr hpos,by cases s; simp_all⟩

@[simp] theorem mem_slots (T : Trace) (s : Slot) : s∈T.slots ↔ T.valid s := by
  constructor
  · intro h
    obtain ⟨r,hr,hm⟩:=List.mem_flatMap.mp h
    obtain ⟨rs,pos⟩:= (T.mem_rowSlots r s).1 hm
    exact ⟨rs ▸ List.mem_range.mp hr,rs ▸ pos⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨s.row,List.mem_range.mpr h.1,(T.mem_rowSlots _ _).2 ⟨rfl,h.2⟩⟩

theorem nodup_slots (T : Trace) : T.slots.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    exact List.Pairwise.map _ (fun _ _ h e => h (congrArg Slot.pos e)) List.nodup_range
  · apply List.Pairwise.imp (l := List.range T.rowCount) (R := (· ≠ ·)) _ List.nodup_range
    intro r s n x hx y hy xy
    have a := (T.mem_rowSlots r x).1 hx
    have b := (T.mem_rowSlots s y).1 hy
    exact n (a.1.symm.trans ((congrArg Slot.row xy).trans b.1))

def edges (T : Trace) := T.slots.filter (fun s => decide (s.pos+1<T.width s.row) && (T.previous s).isSome)

@[simp] theorem mem_edges (T : Trace) (s : Slot) : s∈T.edges ↔ T.edge s := by
  simp [edges,edge,nonterminal]

theorem nodup_edges (T : Trace) : T.edges.Nodup := List.Pairwise.filter _ T.nodup_slots

def noNext (T : Trace) := T.slots.filter (fun s => (T.next s).isNone)

def noPrevious (T : Trace) := T.slots.filter (fun s => (T.previous s).isNone)

/-- Each failed forward offset is either the last unavailable position of its
source row, an unmatched physical-key occurrence, or the final position of
its destination row. Offsets one and two require at most one last unavailable
position on any row because every original edge position was nonterminal. -/
inductive MissLabel where
  | short (sourceRow : Nat)
  | unmatched (physicalOccurrence : Slot)
  | finalHit (destinationRow : Nat)
  deriving DecidableEq, Repr

private def witness (T : Trace) (d : Nat) (a : Slot) : MissLabel :=
  if a.pos+d<T.width a.row then
    match T.next (a.after d) with
    | none => .unmatched (a.after d)
    | some b => .finalHit b.row
  else .short a.row

private def witnesses (T : Trace) : List MissLabel :=
  (List.range T.rowCount).map .short ++ T.noNext.map .unmatched ++ (List.range T.rowCount).map .finalHit

def boundary (T : Trace) := 2*T.rowCount+T.noNext.length

private theorem witnesses_length (T : Trace) : T.witnesses.length=T.boundary := by
  simp [witnesses,boundary]; omega

private theorem witness_in (T : Trace) {a : Slot} {d : Nat} (ha : T.edge a) :
    T.witness d a ∈ T.witnesses := by
  unfold witness
  split
  · next good =>
    cases hn : T.next (a.after d) with
    | none =>
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_map_of_mem
      exact List.mem_filter.mpr ⟨(T.mem_slots _).2 ⟨ha.1.1,good⟩,by simp [hn]⟩
    | some b =>
      apply List.mem_append_right
      apply List.mem_map_of_mem
      exact List.mem_range.mpr (T.next_valid _ _ hn).1
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_map_of_mem
    exact List.mem_range.mpr ha.1.1

private theorem after_inj {a b : Slot} {d : Nat} (e : a.after d=b.after d) : a=b := by
  cases a; cases b
  simp [Slot.after] at e
  simp [e.1,e.2]

private theorem next_inj (T : Trace) {a b c : Slot} (h1 : T.next a=some c) (h2 : T.next b=some c) : a=b := by
  exact Option.some.inj (((T.inverse _ _).1 h1).symm.trans ((T.inverse _ _).1 h2))

private theorem witness_inj (T : Trace) {a b : Slot} {d : Nat} (hd : d≤2)
    (ha : T.edge a) (hb : T.edge b) (fa : T.jump d a=none) (fb : T.jump d b=none)
    (eq : T.witness d a=T.witness d b) : a=b := by
  by_cases aa : a.pos+d<T.width a.row <;> by_cases ab : b.pos+d<T.width b.row
  · cases na : T.next (a.after d) with
    | none =>
      cases nb : T.next (b.after d) with
      | none => exact after_inj (by simpa [witness,aa,ab,na,nb] using eq)
      | some y => simp [witness,aa,ab,na,nb] at eq
    | some x =>
      cases nb : T.next (b.after d) with
      | none => simp [witness,aa,ab,na,nb] at eq
      | some y =>
        have term {u v : Slot} (av : u.pos+d<T.width u.row) (nv : T.next (u.after d)=some v)
            (f : T.jump d u=none) : v.pos+1=T.width v.row := by
          have bound := (T.next_valid _ _ nv).2
          by_cases short : v.pos+1<T.width v.row
          · simp [jump,av,nv,short] at f
          · omega
        have er : x.row=y.row := by simpa [witness,aa,ab,na,nb] using eq
        have ex := term aa na fa; have ey := term ab nb fb
        have epos : x.pos=y.pos := by rw [er] at ex; omega
        have same : x=y := by cases x; cases y; simp_all
        subst y
        exact after_inj (T.next_inj na nb)
  · cases hn : T.next (a.after d) <;> simp [witness,aa,ab,hn] at eq
  · cases hn : T.next (b.after d) <;> simp [witness,aa,ab,hn] at eq
  · have er : a.row=b.row := by simpa [witness,aa,ab] using eq
    have nx := ha.2.1; have ny := hb.2.1
    unfold nonterminal at nx ny
    rw [er] at nx aa
    have epos : a.pos=b.pos := by omega
    cases a; cases b; simp_all

private theorem length_inject (xs : List α) (ys : List β) (f : α→β) (nd : xs.Nodup)
    (mem : ∀ x∈xs, f x∈ys) (inject : ∀ a∈xs, ∀ b∈xs, f a=f b → a=b) :
    xs.length ≤ ys.length := by
  have np : (xs.map f).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun ha hb neq hit => neq (inject _ ha _ hb hit)))
  have sub : xs.map f ⊆ ys := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact mem a ha
  simpa using np.length_le_of_subset sub

private theorem filtered_nodup {xs : List α} (p : α→Bool) (h : xs.Nodup) : (xs.filter p).Nodup :=
  List.Pairwise.filter p h

private theorem partition_length (xs : List α) (p : α→Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun x => !(p x))).length := by
  induction xs with
  | nil => simp
  | cons a as ih => cases e : p a <;> simp [e,ih,List.filter] <;> omega

theorem failed_jump_bound (T : Trace) (d : Nat) (hd : d≤2) :
    (T.edges.filter (fun a => (T.jump d a).isNone)).length ≤ T.boundary := by
  rw [←T.witnesses_length]
  apply length_inject _ _ (T.witness d) (filtered_nodup _ T.nodup_edges)
  · intro a ha
    exact T.witness_in ((T.mem_edges _).1 (List.mem_filter.mp ha).1)
  · intro a ha b hb e
    obtain ⟨ha,fa⟩ := List.mem_filter.mp ha
    obtain ⟨hb,fb⟩ := List.mem_filter.mp hb
    exact T.witness_inj hd ((T.mem_edges _).1 ha) ((T.mem_edges _).1 hb)
      (Option.isNone_iff_eq_none.mp fa) (Option.isNone_iff_eq_none.mp fb) e


abbrev Triple := Slot × Slot × Slot

/-- Triple coordinates are its first short edge, second short edge, long edge. -/
def face (T : Trace) (e : Slot) : Option Triple := do
  let a ← T.P e
  let b ← T.P a
  let c ← T.S e
  pure (a,b,c)

def triangles (T : Trace) : List Triple := T.edges.filterMap T.face

theorem face_spec (T : Trace) (e a b c : Slot) :
    T.face e=some (a,b,c) ↔ T.P e=some a ∧ T.P a=some b ∧ T.S e=some c := by
  simp [face,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,h1,_,h2,_,h3,rfl,rfl,rfl⟩; exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩; exact ⟨a,h1,b,h2,c,h3,rfl,rfl,rfl⟩

theorem face_coordinates (T : Trace) {a b c : Slot} (hf : (a,b,c)∈T.triangles) :
    ∃ i j k, i<j ∧ j<k ∧ T.coords a=some (i,j) ∧ T.coords b=some (j,k) ∧ T.coords c=some (i,k) := by
  obtain ⟨e,he,hf⟩ := List.mem_filterMap.mp hf
  obtain ⟨_,_,hp⟩ := (T.mem_edges _).1 he
  obtain ⟨old,prev⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨fs,ss,ls⟩ := (T.face_spec ..).1 hf
  obtain ⟨fc,sc,lc,inc1,inc2⟩ := T.chronological_triangle prev fs ss ls
  exact ⟨e.row,a.row,T.G old.row,inc1,inc2,fc,sc,lc⟩

/-- At the receiving row, the short right edge is literally the next
strict record after the long edge. No general-position repair is needed. -/
theorem face_adjacent (T : Trace) {a b c : Slot} (hf : (a,b,c)∈T.triangles) :
    b = c.after 1 := by
  obtain ⟨e,he,hf⟩ := List.mem_filterMap.mp hf
  obtain ⟨_,_,hp⟩ := (T.mem_edges _).1 he
  obtain ⟨old,prev⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨first,second,long⟩ := (T.face_spec ..).1 hf
  have ap := T.jump_properties first
  have bp := T.jump_properties second
  have cp := T.jump_properties long
  have bkey : T.key b = T.terminal e.row := bp.2.2.2.2.trans
    (T.next_terminal a (e.after 1) ap.2.1 ((T.jump_spec ..).1 second).1)
  have ckey : T.key (c.after 1) = T.terminal e.row :=
    T.next_terminal c (e.after 2) cp.2.1 cp.1.2.1
  have br : b.row=T.G old.row := (T.p_head second).trans (congrArg T.release
    (ap.2.2.2.2.trans (T.next_terminal e old prev ((T.jump_spec ..).1 first).1)))
  have cr := T.s_head prev long
  exact T.unique_key b (c.after 1) (br.trans cr.symm) bp.1.1.2 cp.1.2.1 (bkey.trans ckey.symm)

def left (tr : Triple) := tr.1
def right (tr : Triple) := tr.2.1
def long (tr : Triple) := tr.2.2

/-- All three lists are individually injective partially defined functions of
base edges (the bases are not part of the returned chronological triples). -/
theorem inject_ports (T : Trace) {e e' : Slot} {t t' : Triple}
    (h : T.face e=some t) (h' : T.face e'=some t') :
    (left t=left t' → e=e') ∧ (right t=right t' → e=e') ∧ (long t=long t' → e=e') := by
  obtain ⟨a,b,c⟩ := t; obtain ⟨a',b',c'⟩ := t'
  obtain ⟨p,p2,s⟩ := (T.face_spec ..).1 h
  obtain ⟨p',p2',s'⟩ := (T.face_spec ..).1 h'
  constructor
  · intro same; change a=a' at same; subst a'; exact T.jump_injective p p'
  constructor
  · intro same; change b=b' at same; subst b'
    have aa := T.jump_injective p2 p2'; subst a'; exact T.jump_injective p p'
  · intro same; change c=c' at same; subst c'; exact T.jump_injective s s'

private theorem port_nodup (T : Trace) (port : Triple → Slot)
    (inj : ∀ e e' t t', T.face e=some t → T.face e'=some t' → port t=port t' → e=e') :
    (T.triangles.map port).Nodup := by
  rw [triangles,List.map_filterMap]
  apply List.Pairwise.filterMap _ _ T.nodup_edges
  intro e f neq x hx y hy xy
  subst y
  cases h1 : T.face e with
  | none => simp [h1] at hx
  | some t =>
    cases h2 : T.face f with
    | none => simp [h2] at hy
    | some u =>
      have tx : port t=x := by simpa [h1] using hx
      have ux : port u=x := by simpa [h2] using hy
      exact neq (inj _ _ _ _ h1 h2 (tx.trans ux.symm))

private theorem length_filterMap_plus_unmatched (xs : List α) (f : α→Option β) :
    xs.length = (xs.filterMap f).length + (xs.filter (fun x => (f x).isNone)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hx : f x <;> simp [List.filterMap,List.filter,hx,ih] <;> omega

private abbrev failed (T : Trace) (d : Nat) := T.edges.filter (fun x => (T.jump d x).isNone)

private def faceWitness (T : Trace) (e : Slot) : Sum Slot (Sum Slot Slot) :=
  match T.P e with
  | none => .inl e
  | some a => if (T.P a).isNone then .inr (.inl a) else .inr (.inr e)

private def faceWitnesses (T : Trace) : List (Sum Slot (Sum Slot Slot)) :=
  (T.failed 1).map .inl ++ (T.failed 1).map (fun e => .inr (.inl e)) ++
  (T.failed 2).map (fun e => .inr (.inr e))

private theorem faceWitness_mem (T : Trace) {e : Slot} (he : e∈T.edges) (hx : T.face e=none) :
    T.faceWitness e ∈ T.faceWitnesses := by
  cases hp : T.P e with
  | none =>
    have lost : e∈T.failed 1 := List.mem_filter.mpr ⟨he,by simp [hp]⟩
    simpa only [faceWitnesses,faceWitness,hp] using List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f:=Sum.inl) lost))
  | some a =>
    cases ha : T.P a with
    | none =>
      have ae := (T.mem_edges a).2 (T.jump_properties hp).1
      have lost : a∈T.failed 1 := List.mem_filter.mpr ⟨ae,by simp [ha]⟩
      simpa only [faceWitnesses,faceWitness,hp,ha,Option.isNone_none,↓reduceIte] using List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f:=fun x=>Sum.inr (Sum.inl x)) lost))
    | some b =>
      cases hs : T.S e with
      | none =>
        have lost : e∈T.failed 2 := List.mem_filter.mpr ⟨he,by simp [hs]⟩
        simpa only [faceWitnesses,faceWitness,hp,ha,Option.isNone_some,Bool.false_eq_true,↓reduceIte] using List.mem_append_right _ (List.mem_map_of_mem (f:=fun x=>Sum.inr (Sum.inr x)) lost)
      | some c => simp [face,hp,ha,hs] at hx

private theorem faceWitness_inj (T : Trace) {e f : Slot} (same : T.faceWitness e=T.faceWitness f) : e=f := by
  cases h : T.P e <;> cases h' : T.P f <;> simp only [faceWitness,h,h'] at same
  case none.none => exact Sum.inl.inj same
  case none.some => split at same <;> contradiction
  case some.none => split at same <;> contradiction
  case some.some a b =>
    by_cases x : (T.P a).isNone <;> by_cases y : (T.P b).isNone <;> simp [x,y] at same
    · subst b; exact T.jump_injective h h'
    · exact same

/-- Number of omitted bases, equivalently number omitted from EACH port
list because the ports are injective. No unspecified asymptotic constant
appears in the finite accounting. -/
theorem triangle_coverage (T : Trace) : T.edges.length ≤ T.triangles.length + 3*T.boundary := by
  let bad := T.edges.filter (fun e => (T.face e).isNone)
  have miss : bad.length ≤ T.faceWitnesses.length := by
    apply length_inject _ _ T.faceWitness (filtered_nodup _ T.nodup_edges)
    · intro e he; obtain ⟨h,hn⟩ := List.mem_filter.mp he
      exact T.faceWitness_mem h (Option.isNone_iff_eq_none.mp hn)
    · intro e _ f _ same; exact T.faceWitness_inj same
  have b1 := T.failed_jump_bound 1 (by decide)
  have b2 := T.failed_jump_bound 2 (by decide)
  simp only [faceWitnesses,List.length_append,List.length_map] at miss
  change (T.failed 1).length ≤ T.boundary at b1
  change (T.failed 2).length ≤ T.boundary at b2
  have part : T.edges.length=T.triangles.length+bad.length := length_filterMap_plus_unmatched ..
  omega

/-- Convenient finite-list input to averaging. Each projection of the triangle
list uses distinct actual edges, and every individual projection misses at most
three times the one-move boundary. -/
theorem triangle_lists (T : Trace) :
    (T.triangles.map left).Nodup ∧ (T.triangles.map right).Nodup ∧ (T.triangles.map long).Nodup ∧
    (∀ t∈T.triangles, left t∈T.edges ∧ right t∈T.edges ∧ long t∈T.edges) ∧
    T.edges.length ≤ T.triangles.length + 3*T.boundary := by
  refine ⟨T.port_nodup _ (fun _ _ _ _ h h' => (T.inject_ports h h').1),
    T.port_nodup _ (fun _ _ _ _ h h' => (T.inject_ports h h').2.1),
    T.port_nodup _ (fun _ _ _ _ h h' => (T.inject_ports h h').2.2),?_,T.triangle_coverage⟩
  rintro ⟨a,b,c⟩ he
  obtain ⟨e,_,h⟩ := List.mem_filterMap.mp he
  obtain ⟨ha,hb,hc⟩ := (T.face_spec ..).1 h
  exact ⟨(T.mem_edges _).2 (T.jump_properties ha).1,(T.mem_edges _).2 (T.jump_properties hb).1,
    (T.mem_edges _).2 (T.jump_properties hc).1⟩

/-- On a physical lifetime list, `some a` is a marked actual near occurrence
and `none` an actual far contact. All adjacent near contacts must be returned as
successors by the trace, including on two consecutive service rows. -/
def follows (T : Trace) (before : Option Slot) : List (Option Slot) → Prop
  | [] => True
  | head :: tail =>
    (∀ a b, before=some a → head=some b → T.next a=some b) ∧ T.follows head tail

/-- Entries charged to a far contact, or to the unique end of a lifetime. -/
private def interrupted (before : Option Slot) : List (Option Slot) → List Slot
  | [] => before.toList
  | head :: tail =>
    (if head.isNone then before.toList else []) ++ interrupted head tail

def farCount : List (Option Slot) → Nat
  | [] => 0
  | head :: tail => (if head.isNone then 1 else 0) + farCount tail

private theorem interrupted_count (before : Option Slot) (xs : List (Option Slot)) :
    (interrupted before xs).length ≤ 1 + farCount xs := by
  induction xs generalizing before with
  | nil => cases before <;> simp [interrupted,farCount]
  | cons x xs ih =>
    have h := ih x
    cases x <;> cases before <;> simp [interrupted,farCount] at * <;> omega

private theorem interrupted_covers (T : Trace) {a : Slot} (dead : T.next a=none)
    (xs : List (Option Slot)) (before : Option Slot) (ok : T.follows before xs)
    (appears : before=some a ∨ some a∈xs) : a∈interrupted before xs := by
  induction xs generalizing before with
  | nil =>
    have eq : before=some a := by simpa using appears
    simp [interrupted,eq]
  | cons x xs ih =>
    obtain ⟨step,rest⟩ := ok
    rcases appears with was | later
    · subst before
      cases x with
      | none => simp [interrupted]
      | some b => exact False.elim (by have := step a b rfl rfl; simp [dead] at this)
    · have inTail : x=some a ∨ some a∈xs := by simpa [eq_comm] using later
      exact List.mem_append_right _ (ih x rest inTail)

/-- One stream per true key lifetime. A given concrete deque execution supplies
these lists simply by sorting its individual key contacts in time. -/
structure Ledger (T : Trace) where
  streams : List (List (Option Slot))
  coverage : ∀ a∈T.slots, ∃ runs∈streams, some a∈runs
  consistent : ∀ runs∈streams, T.follows none runs

private theorem interruptions_count (xs : List (List (Option Slot))) :
    (xs.flatMap (interrupted none)).length ≤ xs.length + (xs.map farCount).sum := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    have h := interrupted_count none hd
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem unmatched_accounting (T : Trace) (L : T.Ledger) :
    T.noNext.length ≤ L.streams.length + (L.streams.map farCount).sum := by
  apply Nat.le_trans _ (interruptions_count L.streams)
  apply List.Nodup.length_le_of_subset (filtered_nodup _ T.nodup_slots)
  intro a ha
  obtain ⟨mem,dead⟩ := List.mem_filter.mp ha
  obtain ⟨stream,inside,contains⟩ := L.coverage a mem
  exact List.mem_flatMap.mpr ⟨stream,inside,T.interrupted_covers
    (Option.isNone_iff_eq_none.mp dead) stream none (L.consistent _ inside) (Or.inr contains)⟩

theorem physical_triangle_coverage (T : Trace) (L : T.Ledger) :
    T.edges.length ≤ T.triangles.length +
      3*(2*T.rowCount + L.streams.length + (L.streams.map farCount).sum) := by
  have cert := T.triangle_coverage
  have loss := T.unmatched_accounting L
  unfold boundary at cert
  omega

private theorem live_le (xs : List Slot) (nd : xs.Nodup)
    (f g : Slot→Option Slot) (valid : ∀ a b, f a=some b → b∈xs)
    (back : ∀ a b, f a=some b → g b=some a) :
    (xs.filter (fun a => (f a).isSome)).length ≤ (xs.filter (fun b => (g b).isSome)).length := by
  apply length_inject _ _ (fun a => (f a).getD a) (filtered_nodup _ nd)
  · intro a ha
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp ha).2
    simp only [h,Option.getD_some]
    exact List.mem_filter.mpr ⟨valid _ _ h,by simp [back _ _ h]⟩
  · intro a ha b hb same
    obtain ⟨c,h1⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp ha).2
    obtain ⟨d,h2⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hb).2
    simp [h1,h2] at same
    subst d
    exact Option.some.inj ((back _ _ h1).symm.trans (back _ _ h2))

private theorem matched_partition (xs : List Slot) (f : Slot→Option Slot) :
    xs.length = (xs.filter (fun x => (f x).isSome)).length +
      (xs.filter (fun x => (f x).isNone)).length := by
  have negative : (fun x => !(f x).isSome) = (fun x => (f x).isNone) := by
    funext x; cases f x <;> rfl
  simpa only [negative] using partition_length xs (fun x => (f x).isSome)

theorem unmatched_balance (T : Trace) : T.noPrevious.length=T.noNext.length := by
  have n := live_le T.slots T.nodup_slots T.next T.previous
    (fun a b h => (T.mem_slots _).2 (T.next_valid a b h)) (fun a b h => (T.inverse a b).1 h)
  have p := live_le T.slots T.nodup_slots T.previous T.next
    (fun a b h => (T.mem_slots _).2 (T.prev_valid b a h)) (fun a b h => (T.inverse b a).2 h)
  have np := matched_partition T.slots T.next
  have pp := matched_partition T.slots T.previous
  unfold noPrevious noNext
  omega

/-- Every true near contact is an edge, a terminal, or an unmatched arrival.
The latter are in bijective count with unmatched departures. -/
theorem true_contact_coverage (T : Trace) (L : T.Ledger) :
    T.slots.length ≤ T.edges.length + T.rowCount +
      L.streams.length + (L.streams.map farCount).sum := by
  let terms := (List.range T.rowCount).map (fun r => (⟨r,T.width r-1⟩ : Slot))
  have subset : T.slots ⊆ T.edges ++ T.noPrevious ++ terms := by
    intro a ha
    have av := (T.mem_slots a).1 ha
    rw [List.mem_append,List.mem_append]
    by_cases old : (T.previous a).isSome
    · by_cases nt : T.nonterminal a
      · exact Or.inl (Or.inl ((T.mem_edges _).2 ⟨av,nt,old⟩))
      · right
        apply List.mem_map.mpr
        refine ⟨a.row,List.mem_range.mpr av.1,?_⟩
        have width := av.2
        unfold nonterminal at nt
        have pos : T.width a.row - 1 = a.pos := by omega
        cases a; simp_all
    · left; right
      exact List.mem_filter.mpr ⟨ha,by cases h : T.previous a <;> simp_all⟩
  have covers := T.nodup_slots.length_le_of_subset subset
  have balance := T.unmatched_balance
  have ledger := T.unmatched_accounting L
  simp only [terms,List.length_append,List.length_map,List.length_range] at covers
  omega

/-- Additional order facts of a genuine stack. The source is deleted and
never returns. A farther selected key has an older stack parent that dies
strictly later than the parent of any nearer selected key. These facts are
needed only for the optional outgoing adjacency conclusion. -/
structure StackOrder (T : Trace) where
  source_gone : ∀ x y, T.next x=some y → 0<x.pos
  release_order : ∀ x y, x.row=y.row → T.nonterminal x → T.nonterminal y → x.pos<y.pos →
    T.release (T.key x)<T.release (T.key y)

private theorem release_le (T : Trace) (O : T.StackOrder) {x y : Slot}
    (same : x.row=y.row) (v : T.nonterminal x) (w : T.nonterminal y) (h : x.pos≤y.pos) :
    T.release (T.key x)≤T.release (T.key y) := by
  rcases Nat.lt_or_eq_of_le h with lt|eq
  · exact Nat.le_of_lt (O.release_order x y same v w lt)
  · have equal : x=y := by cases x; cases y; simp_all
    rw [equal]; exact Nat.le_refl _

/-- The left child and the long edge use consecutive outgoing chronological
heads, including among all genuine nonterminal matched contacts in that row. -/
theorem face_adjacent_out (T : Trace) (O : T.StackOrder) {a b c : Slot}
    (hf : (a,b,c)∈T.triangles) (i : Nat) (x : Slot)
    (base : T.coords a=some (i,a.row)) (fromRow : T.coords x=some (i,x.row)) :
    ¬(a.row<x.row ∧ x.row<c.row) := by
  obtain ⟨e,he,hf⟩ := List.mem_filterMap.mp hf
  obtain ⟨first,_,long⟩ := (T.face_spec ..).1 hf
  have ac := (T.jump_properties first).2.2.1
  have er : e.row=i := (Prod.mk.inj (Option.some.inj (ac.symm.trans base))).1
  have cp := (T.jump_spec ..).1 long
  have epos := ((T.mem_edges _).1 he).2.1
  have cen : T.nonterminal (e.after 1) := cp.1
  have ar := T.p_head first
  have cn := cp.2.1
  rw [←double_after] at cn
  have cr := T.parent_release (e.after 1) c cn
  cases hx : T.previous x with
  | none => simp [coords,hx] at fromRow
  | some y =>
    have cy : (y.row,x.row)=(i,x.row) := by simpa [coords,hx] using fromRow
    have yr := (Prod.mk.inj cy).1.trans er.symm
    have hn := (T.inverse y x).2 hx
    have pos := O.source_gone y x hn
    let q : Slot := ⟨y.row,y.pos-1⟩
    have succ : q.after 1=y := by
      have p : y.pos-1+1 = y.pos := by omega
      cases y; simp_all [q,Slot.after]
    have inside := (T.prev_valid _ _ hx).2
    have qn : T.nonterminal q := by dsimp [q,nonterminal]; omega
    rw [←succ] at hn
    have qt := T.parent_release q x hn
    intro ⟨lo,hi⟩
    by_cases le : q.pos≤e.pos
    · have low := T.release_le O (x:=q) (y:=e) yr qn epos le
      omega
    · have ge : (e.after 1).pos ≤ q.pos := by dsimp [Slot.after]; omega
      have high := T.release_le O (x:=e.after 1) (y:=q) yr.symm cen qn ge
      omega

end Trace
end DequeTransport
