import Geometry.Scan

/-! The path conjecture for ordinary geometric Greedy on a fixed dictionary.
A path word requests the minimum or maximum unrequested rank at each step.
Both comparisons below use the actual running-record update on the supplied
initial heights. In particular, requests near the end of the untouched
interval can reach the opposite, already-searched part of the dictionary. -/

namespace DequePathSearch

open DequeHeights

/-- One ordinary static search. The arguments list all keys strictly to the
left and right in increasing rank order, with the requested key between. -/
def searchRow (t : Int) (left : List Int) (x : Int) (right : List Int) : List Int :=
  (scanFrom t x left.reverse).reverse ++ t :: scanFrom t x right

/-- Ordinary Greedy searches at the specified zero-based rank in a fixed
height array, updating scores on both sides simultaneously. -/
def searchAt (t : Int) (xs : List Int) (rank : Nat) : List Int :=
  match xs.drop rank with
  | [] => xs
  | x :: right => searchRow t (xs.take rank) x right

theorem searchAt_split (t : Int) (L : List Int) (x : Int) (R : List Int) :
    searchAt t (L ++ x :: R) L.length = searchRow t L x R := by
  simp [searchAt]

def searchCost (t : Int) (xs : List Int) : List Nat → Nat
  | [] => 0
  | i :: rest =>
    let ys := searchAt t xs i
    ys.count t + searchCost (t+1) ys rest

/-- A word of Boolean endpoint choices (true = right) interpreted as static
ranks in the original dictionary. The untouched interval starts at rank l
and contains n keys. -/
def ranks (l n : Nat) : List Bool → List Nat
  | [] => []
  | right :: rest =>
    (if right then l + n - 1 else l) ::
      ranks (if right then l else l+1) (n-1) rest

def endpoint (right : Bool) : Operation := if right then .popR else .popL

def deletes (t : Int) : List Bool → Program
  | [] => []
  | right :: rest => (t, endpoint right) :: deletes (t+1) rest

/-- Outward-facing ray through a previously searched exterior. Its first
key attains the maximum of that exterior. -/
def Guarded : List Int → Prop
  | [] => True
  | x :: xs => ∀ y ∈ xs, y ≤ x

private theorem scanFrom_append (t b : Int) (a d : List Int) :
    scanFrom t b (a ++ d) = scanFrom t b a ++ scanFrom t (a.foldl max b) d := by
  induction a generalizing b with
  | nil => simp [scanFrom]
  | cons x xs ih =>
    by_cases bx : b < x
    · simp [scanFrom, bx, Int.max_eq_right (Int.le_of_lt bx), ih]
    · simp [scanFrom, bx, Int.max_eq_left (by omega : x ≤ b), ih]

private theorem scanFrom_length (t b : Int) (xs : List Int) :
    (scanFrom t b xs).length = xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => by_cases lt : b < x <;> simp [scanFrom, lt, ih]

private theorem scanFrom_bounded (t b : Int) (xs : List Int) (bound : ∀ y ∈ xs, y < t) :
    ∀ y ∈ scanFrom t b xs, y ≤ t := by
  induction xs generalizing b with
  | nil => simp [scanFrom]
  | cons x xs ih =>
    have tail : ∀ y ∈ xs, y < t := fun y m => bound y (by simp [m])
    have head := bound x (by simp)
    by_cases lt : b < x
    · simpa [scanFrom, lt] using ih x tail
    · simp [scanFrom, lt]
      exact ⟨by omega, ih b tail⟩

private theorem guardedScan (t b : Int) (xs : List Int) (guard : Guarded xs)
    (bound : ∀ y ∈ xs, y < t) :
    Guarded (scanFrom t b xs) ∧ (scanFrom t b xs).count t ≤ 1 := by
  cases xs with
  | nil => simp [scanFrom, Guarded]
  | cons x xs =>
    change ∀ y ∈ xs, y ≤ x at guard
    have no : t ∉ xs := fun mem => Int.lt_irrefl _ (bound t (by simp [mem]))
    have xlt := bound x (by simp)
    by_cases lt : b < x
    · simp [scanFrom, lt, scanFrom_le t x xs guard, List.count_eq_zero.mpr no, Guarded]
      exact fun y mem => Int.le_of_lt (bound y (by simp [mem]))
    · have small : ∀ y ∈ xs, y ≤ b := fun y mem => by
        have := guard y mem
        omega
      have xt : x ≠ t := by omega
      simp [scanFrom, lt, scanFrom_le t b xs small, List.count_cons_of_ne xt,
        List.count_eq_zero.mpr no, Guarded]
      exact guard

structure Frame where
  /-- Closest to the untouched interval first. -/
  left : List Int
  active : List Int
  /-- Closest to the untouched interval first. -/
  right : List Int

def Frame.full (s : Frame) := s.left.reverse ++ s.active ++ s.right

def Frame.flip (s : Frame) : Frame := ⟨s.right, s.active.reverse, s.left⟩

@[simp] theorem Frame.flip_flip (s : Frame) : s.flip.flip = s := by cases s; simp [Frame.flip]
@[simp] theorem Frame.flip_full (s : Frame) : s.flip.full = s.full.reverse := by
  simp [Frame.flip, Frame.full, List.append_assoc]

/-- The exterior invariants mention only their own outer tails. The active
middle can contain any height profile, with ties allowed. -/
structure Frame.Good (s : Frame) (t : Int) : Prop where
  gl : Guarded s.left
  gr : Guarded s.right
  fresh : ∀ y ∈ s.full, y < t

theorem Frame.Good.flip {s : Frame} {t : Int} (g : s.Good t) : s.flip.Good t :=
  ⟨g.gr, g.gl, by simpa using g.fresh⟩

def Frame.leftStep (s : Frame) (t : Int) : Frame :=
  match s.active with
  | [] => s
  | x :: a =>
    ⟨t :: scanFrom t x s.left, scanFrom t x a, scanFrom t (a.foldl max x) s.right⟩

def Frame.step (s : Frame) (t : Int) (right : Bool) : Frame :=
  if right then (s.flip.leftStep t).flip else s.leftStep t

private theorem unsnoc {A : List Int} (h : A ≠ []) : ∃ a x, A = a ++ [x] := by
  cases he : A.reverse with
  | nil =>
    have emp : A = [] := by simpa using congrArg List.reverse he
    exact False.elim (h emp)
  | cons x xs => exact ⟨xs.reverse, x, by simpa using congrArg List.reverse he⟩

private theorem leftRow (L : List Int) (x : Int) (a R : List Int) (t : Int) :
    (Frame.mk L (x :: a) R |>.leftStep t).full =
      searchRow t L.reverse x (a ++ R) := by
  simp [Frame.leftStep, Frame.full, searchRow, scanFrom_append, List.append_assoc]

private theorem flipRow (t : Int) (L : List Int) (x : Int) (R : List Int) :
    (searchRow t L x R).reverse = searchRow t R.reverse x L.reverse := by
  simp [searchRow, List.append_assoc]

theorem Frame.row_eq (s : Frame) (t : Int) (r : Bool) (live : s.active ≠ []) :
    (s.step t r).full =
      searchAt t s.full (if r then s.left.length + s.active.length - 1 else s.left.length) := by
  obtain ⟨L,A,R⟩ := s
  cases r with
  | false =>
    cases A with
    | nil => exact False.elim (live rfl)
    | cons x a =>
      have h := searchAt_split t L.reverse x (a ++ R)
      simpa [Frame.full, Frame.step, List.append_assoc, ← leftRow L x a R t] using h.symm
  | true =>
    obtain ⟨a,x,hA⟩ := unsnoc (A := A) live
    subst A
    have h := searchAt_split t (L.reverse ++ a) x R
    have row := congrArg List.reverse (leftRow R x a.reverse L t)
    simp only [flipRow, List.reverse_reverse, List.reverse_append] at row
    simpa [Frame.full, Frame.step, Frame.flip, List.append_assoc, Nat.add_assoc] using
      row.trans (by simpa [List.append_assoc] using h.symm)

theorem Frame.active_eq (s : Frame) (t : Int) (r : Bool) :
    (s.step t r).active = heightStep t (endpoint r) s.active := by
  cases r with
  | false => cases h : s.active <;> simp [Frame.step, Frame.leftStep, endpoint, heightStep, h, scan]
  | true =>
    cases h : s.active.reverse with
    | nil =>
      have emp : s.active = [] := by simpa using congrArg List.reverse h
      simp [Frame.step, Frame.leftStep, endpoint, heightStep, Frame.flip, emp, scan]
    | cons x xs => simp [Frame.step, Frame.leftStep, endpoint, heightStep, Frame.flip, h, scan]

structure RowBounds (old : Frame) (t : Int) (r : Bool) : Prop where
  good : (old.step t r).Good (t+1)
  leftLength : (old.step t r).left.length = if r then old.left.length else old.left.length+1
  activeLength : (old.step t r).active.length = old.active.length-1
  lower : heightCost t (endpoint r) old.active ≤ (old.step t r).full.count t
  upper : (old.step t r).full.count t ≤ heightCost t (endpoint r) old.active + 2

private theorem leftBounds (L : List Int) (x : Int) (a R : List Int) (t : Int)
    (g : (Frame.mk L (x :: a) R).Good t) :
    RowBounds (Frame.mk L (x :: a) R) t false := by
  have sl : ∀ y ∈ L, y < t := fun y mem => g.fresh y (by simp [Frame.full, mem])
  have sa : ∀ y ∈ a, y < t := fun y mem => g.fresh y (by simp [Frame.full, mem])
  have sr : ∀ y ∈ R, y < t := fun y mem => g.fresh y (by simp [Frame.full, mem])
  have left := guardedScan t x L g.gl sl
  have right := guardedScan t (a.foldl max x) R g.gr sr
  have bl := scanFrom_bounded t x L sl
  have bm := scanFrom_bounded t x a sa
  have br := scanFrom_bounded t (a.foldl max x) R sr
  constructor
  · constructor
    · exact bl
    · exact right.1
    · intro y hy
      simp [Frame.step, Frame.leftStep, Frame.full] at hy
      rcases hy with mem | rfl | mem | mem
      · have := bl y mem
        omega
      · omega
      · have := bm y mem
        omega
      · have := br y mem
        omega
  · simp [Frame.step, Frame.leftStep, scanFrom_length]
  · simp [Frame.step, Frame.leftStep, scanFrom_length]
  · simp [Frame.step, Frame.leftStep, Frame.full, heightCost, endpoint, scan]
    omega
  · simp [Frame.step, Frame.leftStep, Frame.full, heightCost, endpoint, scan]
    omega

theorem Frame.rowBounds (s : Frame) (t : Int) (r : Bool) (g : s.Good t) (live : s.active ≠ []) :
    RowBounds s t r := by
  cases r with
  | false =>
    obtain ⟨L,A,R⟩ := s
    cases A with
    | nil => exact False.elim (live rfl)
    | cons x a => exact leftBounds L x a R t g
  | true =>
    obtain ⟨L,A,R⟩ := s
    obtain ⟨a,x,hA⟩ := unsnoc (A := A) live
    subst A
    have g' : (Frame.mk R (x :: a.reverse) L).Good t := by simpa [Frame.flip] using g.flip
    have h := leftBounds R x a.reverse L t g'
    have good := h.good.flip
    constructor
    · simpa [Frame.step, Frame.flip] using good
    · simp [Frame.step, Frame.flip, Frame.leftStep, scanFrom_length]
    · simp [Frame.step, Frame.flip, Frame.leftStep, scanFrom_length]
    · simpa [Frame.step, Frame.flip, Frame.leftStep, Frame.full, heightCost, endpoint,
        List.count_reverse, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using h.lower
    · simpa [Frame.step, Frame.flip, Frame.leftStep, Frame.full, heightCost, endpoint,
        List.count_reverse, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using h.upper

/-- The static execution and the deletion execution start from precisely the
same untouched heights. The comparison is uniform in the exterior profiles
satisfying the two one-sided weak-maximum conditions. -/
theorem compare (s : Frame) (t : Int) (rs : List Bool) (good : s.Good t)
    (legal : rs.length ≤ s.active.length) :
    let dynamic := heightRunCost s.active (deletes t rs)
    let fixed := searchCost t s.full (ranks s.left.length s.active.length rs)
    dynamic ≤ fixed ∧ fixed ≤ dynamic + 2 * rs.length := by
  induction rs generalizing s t with
  | nil => simp [searchCost, ranks, deletes, heightRunCost]
  | cons r rs ih =>
    have live : s.active ≠ [] := by intro h; simp [h] at legal
    have b := s.rowBounds t r good live
    have tail := ih (s.step t r) (t+1) b.good (by
      rw [b.activeLength]
      simp at legal
      omega)
    rw [b.leftLength, b.activeLength, s.active_eq] at tail
    simp only [ranks, searchCost, deletes, heightRunCost, List.length_cons]
    rw [← s.row_eq t r live]
    have lo := b.lower
    have hi := b.upper
    dsimp only at tail ⊢
    omega

/-- Direct sandwich for unmodified Greedy from every fixed initial profile.
The left inequality also transfers a search theorem back to endpoint deletes. -/
theorem path_sandwich (xs : List Int) (t : Int) (rs : List Bool)
    (fresh : ∀ y ∈ xs, y < t) (legal : rs.length ≤ xs.length) :
    heightRunCost xs (deletes t rs) ≤ searchCost t xs (ranks 0 xs.length rs) ∧
    searchCost t xs (ranks 0 xs.length rs) ≤ heightRunCost xs (deletes t rs) + 2*rs.length := by
  let s : Frame := ⟨[],xs,[]⟩
  have g : s.Good t := ⟨trivial, trivial, by simpa [s, Frame.full] using fresh⟩
  simpa [s, Frame.full] using compare s t rs g legal

end DequePathSearch
