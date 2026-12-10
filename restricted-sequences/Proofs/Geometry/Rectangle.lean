import Std

/-! Historical rectangle visibility for mutable deque Greedy.

Time is discrete. 'before r' is the set immediately before row r, and
'before (r+1)' the set just after row r. Marks may be arbitrary valid points
from ordinary touches or updates, including points in obsolete lifetimes.
-/

namespace DequeGeometry

abbrev Keys := Int → Prop

def Extreme (A : Keys) (x : Int) : Prop :=
  (∀ y, A y → x ≤ y) ∨ (∀ y, A y → y ≤ x)

/-- One actual endpoint update; idle rows also allow arbitrary initial-tree
geometric stacks before the positive-time input starts. -/
inductive Row (A B : Keys) : Prop where
  | idle (same : ∀ z, B z ↔ A z)
  | insert (x : Int) (absent : ¬ A x) (extreme : Extreme A x)
      (updated : ∀ z, B z ↔ z = x ∨ A z)
  | delete (x : Int) (present : A x) (extreme : Extreme A x)
      (updated : ∀ z, B z ↔ z ≠ x ∧ A z)

structure History where
  before : Nat → Keys
  mark : Int → Nat → Prop
  row : ∀ r, Row (before r) (before (r + 1))
  mark_valid : ∀ x r, mark x r → before r x ∨ before (r + 1) x
  birth_marked : ∀ x r, ¬ before r x → before (r + 1) x → mark x r

def Death (H : History) (x : Int) (r : Nat) : Prop :=
  H.before r x ∧ ¬ H.before (r + 1) x

def Between (a b x : Int) : Prop :=
  (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

@[simp] theorem between_left (a b : Int) : Between a b a := by unfold Between; omega
@[simp] theorem between_right (a b : Int) : Between a b b := by unfold Between; omega

private theorem no_interior_death {H : History} {r : Nat} {a b z : Int}
    (ha : H.before r a) (hb : H.before r b) (hbw : Between a b z)
    (hza : z ≠ a) (hzb : z ≠ b) : ¬ Death H z r := by
  intro ⟨hz, hnext⟩
  cases H.row r with
  | idle same => exact hnext ((same z).mpr hz)
  | insert k _ _ upd => exact hnext ((upd z).mpr (Or.inr hz))
  | delete k _ ex upd =>
    have hk : z = k := by
      apply Classical.byContradiction
      intro hne
      exact hnext ((upd z).mpr ⟨hne, hz⟩)
    subst k
    rcases ex with low | high
    · have := low a ha
      have := low b hb
      unfold Between at hbw
      omega
    · have := high a ha
      have := high b hb
      unfold Between at hbw
      omega

private theorem birth_excludes_death {H : History} {r : Nat} {x z : Int}
    (hminus : ¬ H.before r x) (hplus : H.before (r + 1) x) : ¬ Death H z r := by
  intro ⟨hz, noZ⟩
  cases H.row r with
  | idle same => exact hminus ((same x).mp hplus)
  | insert k _ _ upd => exact noZ ((upd z).mpr (Or.inr hz))
  | delete k _ _ upd => exact hminus ((upd x).mp hplus).2

/-- The lower-row endpoint may be a birth and the current row may be a
death. All intervening before-states must contain the same key. -/
def Continuous (H : History) (x : Int) (fromRow now : Nat) : Prop :=
  ∀ u, fromRow < u → u ≤ now → H.before u x

/-- Heights encode 0 for an untouched current column, r+1 for its latest
historical mark. These premises only specify the maximum of the old marks;
they say nothing about rectangle visibility. -/
structure Profile (H : History) (now : Nat) (h : Int → Nat) : Prop where
  upper : ∀ x, H.before now x → ∀ r, r < now → H.mark x r → r + 1 ≤ h x
  attained : ∀ x, H.before now x → 0 < h x →
    ∃ r, r < now ∧ H.mark x r ∧ h x = r + 1

private theorem backward {H : History} {x : Int} (u v : Nat) (uv : u ≤ v)
    (atV : H.before v x)
    (noBirth : ∀ j, u ≤ j → j < v → ¬ (¬ H.before j x ∧ H.before (j+1) x)) :
    H.before u x := by
  induction v with
  | zero =>
    have hu : u = 0 := by omega
    simpa [hu] using atV
  | succ v ih =>
    by_cases eq : u = v+1
    · exact eq ▸ atV
    · have hle : u ≤ v := by omega
      have prev : H.before v x := by
        apply Classical.byContradiction
        intro h
        exact noBirth v hle (by omega) ⟨h, atV⟩
      exact ih hle prev (fun j a b => noBirth j a (by omega))

theorem continuous_of_height_le {H : History} {now r : Nat} {h : Int → Nat}
    (prof : Profile H now h) {x : Int} (cur : H.before now x)
    (bound : h x ≤ r+1) : Continuous H x r now := by
  intro u lt le
  apply backward u now le cur
  intro j hj hj' birth
  have := prof.upper x cur j hj' (H.birth_marked x j birth.1 birth.2)
  omega

private theorem forward_between {H : History} {p q z : Int} {b now : Nat}
    (pc : Continuous H p b now) (qc : Continuous H q b now) (bw : Between p q z)
    (zp : z ≠ p) (zq : z ≠ q) {u v : Nat} (base : H.before u z)
    (bu : b < u) (uv : u ≤ v) (vn : v ≤ now) : H.before v z := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases eq : u = v+1
    · exact eq ▸ base
    · have le : u ≤ v := by omega
      have prev := ih le (by omega)
      have nd := no_interior_death (pc v (by omega) (by omega)) (qc v (by omega) (by omega)) bw zp zq
      apply Classical.byContradiction
      intro h
      exact nd ⟨prev, h⟩

/-- Any old mark in the active rectangle's strictly interior columns belongs
to a currently live column. The statement includes a possible deletion
exactly on the bottom row. Such a deletion is excluded by extremality when
both enclosing keys existed, or by the single update on a birth row.
-/
theorem interior_mark_live {H : History} {p q z : Int} {b s now : Nat}
    (pc : Continuous H p b now) (qc : Continuous H q b now)
    (bw : Between p q z) (zp : z ≠ p) (zq : z ≠ q)
    (bs : b ≤ s) (sn : s < now) (mark : H.mark z s) : H.before now z := by
  have pm := pc (s+1) (by omega) (by omega)
  have qm := qc (s+1) (by omega) (by omega)
  have nd : ¬ Death H z s := by
    by_cases hp : H.before s p
    · by_cases hq : H.before s q
      · exact no_interior_death hp hq bw zp zq
      · exact birth_excludes_death hq qm
    · exact birth_excludes_death hp pm
  have start : H.before (s+1) z := by
    rcases H.mark_valid z s mark with d | a
    · apply Classical.byContradiction
      intro w
      exact nd ⟨d, w⟩
    · exact a
  exact forward_between pc qc bw zp zq start (by omega) (by omega) (by omega)

/-- Two variants of the published rectangle convention. With 'qualified'
true, a deletion point exactly on the bottom row is exempt as in Def. 11.
With 'qualified' false, every point in the closed rectangle counts, as in
the literal description of the stair in §4. Both give the same endpoint
visibility theorem. The new row is built simultaneously, so old blockers
have row strictly below now. -/
def Blocker (qualified : Bool) (H : History) (p q : Int) (b now : Nat) : Prop :=
  ∃ z s, H.mark z s ∧ b ≤ s ∧ s < now ∧ Between p q z ∧
    (z ≠ q ∨ s ≠ b) ∧ (qualified = true → s = b → ¬ Death H z s)

def StairOther (qualified : Bool) (H : History) (p q : Int) (now : Nat) : Prop :=
  p ≠ q ∧ ∃ b, b < now ∧ H.mark q b ∧ Continuous H p b now ∧
    Continuous H q b now ∧ ¬ Blocker qualified H p q b now

/-- The strict record condition on the closed segment from p through q,
with q itself excluded from the comparison and every dead column ignored. -/
def Record (H : History) (p q : Int) (now : Nat) (h : Int → Nat) : Prop :=
  p ≠ q ∧ H.before now q ∧
    ∀ z, H.before now z → Between p q z → z ≠ q → h z < h q

/-- The historical active-rectangle algorithm is exactly a strict height
scan. The only time-endpoint assumption is presence of p immediately before
this row, as for a deletion; history columns may be reused without limit. -/
theorem stair_iff_record (qualified : Bool) (H : History) (p q : Int) (now : Nat)
    (h : Int → Nat) (prof : Profile H now h) (pLive : H.before now p) :
    StairOther qualified H p q now ↔ Record H p q now h := by
  constructor
  · rintro ⟨pq, b, bn, qmark, pc, qc, empty⟩
    have qLive := qc now bn (by omega)
    have low := prof.upper q qLive b bn qmark
    have latest : h q = b+1 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨j, jn, mj, hj⟩ := prof.attained q qLive (by omega)
      have bj : b < j := by omega
      exact empty ⟨q, j, mj, by omega, jn, between_right .., Or.inr (by omega),
        (fun _ he => by omega)⟩
    refine ⟨pq, qLive, ?_⟩
    intro z hz bw zq
    apply Classical.byContradiction
    intro notLt
    obtain ⟨j, jn, mj, hj⟩ := prof.attained z hz (by omega)
    have bj : b ≤ j := by omega
    apply empty
    refine ⟨z, j, mj, bj, jn, bw, Or.inl zq, ?_⟩
    intro _ eq
    have present := continuous_of_height_le prof hz (r := j) (by omega)
      (j+1) (by omega) (by omega)
    exact fun death => death.2 present
  · rintro ⟨pq, qLive, rec⟩
    have hp := rec p pLive (between_left ..) pq
    obtain ⟨b, bn, qmark, high⟩ := prof.attained q qLive (by omega)
    have pc := continuous_of_height_le prof pLive (r := b) (by omega)
    have qc := continuous_of_height_le prof qLive (r := b) (by omega)
    refine ⟨pq, b, bn, qmark, pc, qc, ?_⟩
    rintro ⟨z, s, zmark, bs, sn, bw, sides, _⟩
    by_cases zq : z = q
    · subst z
      have upper := prof.upper q qLive s sn zmark
      rcases sides with neq | neq <;> omega
    · have zLive : H.before now z := by
        by_cases zp : z = p
        · exact zp ▸ pLive
        · exact interior_mark_live pc qc bw zp zq bs sn zmark
      have upper := prof.upper z zLive s sn zmark
      have lt := rec z zLive bw zq
      omega

/-- A just-inserted source has no active pair with any earlier point. Its
only touched key is its compulsory source, as in WADS 2015, Fact 21. -/
theorem insert_has_no_other (qualified : Bool) {H : History} {p q : Int} {now : Nat}
    (newSource : ¬ H.before now p) : ¬ StairOther qualified H p q now := by
  rintro ⟨_, b, bn, _, src, _, _⟩
  exact newSource (src now bn (by omega))

/-- Literal maximum over finitely many historical rows of a column. A row
number is shifted by one, leaving zero as a genuine missing-value sentinel.
This definition requires only a membership test for old points; the history
may contain multiple disjoint lifetimes at the same coordinate. -/
noncomputable def latest (H : History) : Nat → Int → Nat := by
  classical
  exact fun now x => Nat.rec 0 (fun r old => if H.mark x r then r+1 else old) now

@[simp] theorem latest_zero (H : History) (x : Int) : latest H 0 x = 0 := rfl

attribute [local instance] Classical.propDecidable

theorem latest_succ (H : History) (r : Nat) (x : Int) :
    latest H (r+1) x = (if H.mark x r then r+1 else latest H r x) := by
  classical
  rfl

theorem latest_le (H : History) (r : Nat) (x : Int) : latest H r x ≤ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [latest_succ]; split <;> omega

private theorem latest_upper (H : History) (x : Int) (now : Nat) :
    ∀ r, r < now → H.mark x r → r+1 ≤ latest H now x := by
  induction now with
  | zero => omega
  | succ now ih =>
    intro r rn mr
    rw [latest_succ]
    split
    · omega
    · rename_i noMark
      have ne : r ≠ now := by intro eq; exact noMark (eq ▸ mr)
      exact ih r (by omega) mr

private theorem latest_attained (H : History) (x : Int) (now : Nat) :
    0 < latest H now x → ∃ r, r < now ∧ H.mark x r ∧ latest H now x = r+1 := by
  induction now with
  | zero => simp
  | succ now ih =>
    rw [latest_succ]
    split
    · rename_i mark
      exact fun _ => ⟨now, by omega, mark, rfl⟩
    · intro pos
      obtain ⟨r, rn, mr, height⟩ := ih pos
      exact ⟨r, by omega, mr, height⟩

theorem latest_profile (H : History) (now : Nat) : Profile H now (latest H now) :=
  ⟨fun x _ => latest_upper H x now, fun x _ => latest_attained H x now⟩

/-- Unconditional latest-height version. All model assumptions occur in
History, which allows any valid endpoint update and all valid old marks. -/
theorem stair_iff_strict_latest (qualified : Bool) (H : History) (p q : Int) (now : Nat)
    (pLive : H.before now p) :
    StairOther qualified H p q now ↔ Record H p q now (latest H now) :=
  stair_iff_record qualified H p q now _ (latest_profile H now) pLive

/-- For a currently live deletion source, even the relaxed test that only
asks for the other column to be live now and the old rectangle to be empty
recognizes exactly the same non-source stair. This removes dependence on a
choice of convention for adjacent deletion/reinsertion rows. -/
def LooseOther (qualified : Bool) (H : History) (p q : Int) (now : Nat) : Prop :=
  p ≠ q ∧ H.before now q ∧ ∃ b, b < now ∧ H.mark q b ∧ ¬ Blocker qualified H p q b now

theorem loose_iff_stair (qualified : Bool) (H : History) (p q : Int) (now : Nat)
    (pLive : H.before now p) :
    LooseOther qualified H p q now ↔ StairOther qualified H p q now := by
  constructor
  · rintro ⟨pq, qLive, b, bn, qb, empty⟩
    let prof := latest_profile H now
    have upper (z : Int) (zLive : H.before now z) (inside : Between p q z) :
        latest H now z ≤ b+1 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨j, jn, jmark, hj⟩ := prof.attained z zLive (by omega)
      have bj : b < j := by omega
      exact empty ⟨z,j,jmark,by omega,jn,inside,Or.inr (by omega),fun _ eq => by omega⟩
    exact ⟨pq, b, bn, qb, continuous_of_height_le prof pLive (upper p pLive (between_left ..)),
      continuous_of_height_le prof qLive (upper q qLive (between_right ..)), empty⟩
  · rintro ⟨pq, b, bn, qb, _, qc, empty⟩
    exact ⟨pq, qc now bn (by omega), b, bn, qb, empty⟩

/-- In the plain closed-rectangle convention of §4, even dispensing with
all active-pair restrictions cannot add a point to an insertion immediately
following the same key's deletion. The old source point blocks every
rectangle, including one whose entire bottom row ties. -/
theorem immediate_reinsertion_closed {H : History} {p q : Int} {r : Nat}
    (lastDeletionMarked : H.mark p r) : ¬ LooseOther false H p q (r+1) := by
  rintro ⟨pq, _, b, bn, _, empty⟩
  exact empty ⟨p, r, lastDeletionMarked, by omega, by omega, between_left ..,
    Or.inl pq, by simp⟩

end DequeGeometry
