import Geometry.Rectangle
import Heights.Cartesian

/-! Integrate historical Greedy rows with the concrete integer-list scan
verified by the independent Cartesian-tree module. Both endpoint orientations
use the same theorem, with keys enumerated from the selected end. -/

namespace DequeGeometry

attribute [local instance] Classical.propDecidable

/-- For a right-end scan the serving order of coordinates is reversed. -/
def keyCoordinate (right : Bool) (x : Int) := if right then -x else x

def ServingOrder (right : Bool) (a b : Int) := keyCoordinate right a < keyCoordinate right b

theorem between_oriented (right : Bool) (p q z : Int) :
    Between p q z ↔ Between (keyCoordinate right p) (keyCoordinate right q) (keyCoordinate right z) := by
  cases right <;> simp [Between, keyCoordinate] <;> omega

def Hit (qualified : Bool) (H : History) (p : Int) (now : Nat) (q : Int) : Prop :=
  q = p ∨ StairOther qualified H p q now

/-- The row-membership definition given by Greedy's simultaneous stair
completion on a single requested endpoint. No old mark's status is changed. -/
def IsGreedyRow (qualified : Bool) (H : History) (p : Int) (now : Nat) : Prop :=
  ∀ q, H.mark q now ↔ Hit qualified H p now q

noncomputable def value (H : History) (now : Nat) (x : Int) : Int := latest H now x

private theorem hit_after_prefix (qualified right : Bool) (H : History) (p q : Int)
    (now : Nat) (mid tail : List Int)
    (active : ∀ z, H.before now z ↔ z ∈ (p :: mid) ++ q :: tail)
    (ordered : ((p :: mid) ++ q :: tail).Pairwise (ServingOrder right)) :
    Hit qualified H p now q ↔ ∀ z ∈ p :: mid, value H now z < value H now q := by
  obtain ⟨first, next, across⟩ := List.pairwise_append.mp ordered
  have pcur := (active p).mpr (by simp)
  have qcur := (active q).mpr (by simp)
  have pqv := across p (by simp) q (by simp)
  have pq : p ≠ q := by intro h; subst q; exact Int.lt_irrefl _ pqv
  have other : Hit qualified H p now q ↔ Record H p q now (latest H now) := by
    simp [Hit, Ne.symm pq, stair_iff_strict_latest qualified H p q now pcur]
  rw [other]
  constructor
  · rintro ⟨_, _, rec⟩ z zm
    have zq := across z zm q (by simp)
    have pz : keyCoordinate right p ≤ keyCoordinate right z := by
      rcases List.mem_cons.mp zm with eq | isin
      · subst z; exact Int.le_refl _
      · exact Int.le_of_lt ((List.pairwise_cons.mp first).1 z isin)
    have zzq : z ≠ q := by intro eq; subst q; exact Int.lt_irrefl _ zq
    have bw := (between_oriented right p q z).mpr (Or.inl ⟨pz, Int.le_of_lt zq⟩)
    have hz := rec z ((active z).mpr (List.mem_append_left _ zm)) bw zzq
    unfold value
    omega
  · intro pre
    refine ⟨pq, qcur, ?_⟩
    intro z zcur bw zq
    have mem := (active z).mp zcur
    rcases List.mem_append.mp mem with m | m
    · have := pre z m
      unfold value at this
      omega
    · rcases List.mem_cons.mp m with eq | m
      · exact False.elim (zq eq)
      · have qz := (List.pairwise_cons.mp next).1 z m
        have zb := (between_oriented right p q z).mp bw
        unfold ServingOrder at qz pqv
        unfold Between at zb
        omega

/-- A simultaneous height update from the strict-record specification on each prefix. -/
theorem scan_prefix (old : Int → Int) (hit : Int → Prop) (fresh : Int)
    (remaining seen : List Int) (bound : Int)
    (maxSpec : ∀ k, bound < k ↔ ∀ z ∈ seen, old z < k)
    (hitSpec : ∀ mid q tail, remaining = mid ++ q :: tail →
      (hit q ↔ ∀ z ∈ seen ++ mid, old z < old q)) :
    remaining.map (fun z => if hit z then fresh else old z) =
      DequeHeights.scanFrom fresh bound (remaining.map old) := by
  induction remaining generalizing seen bound with
  | nil => rfl
  | cons x rest ih =>
    have hx : hit x ↔ bound < old x := by
      simpa using (hitSpec [] x rest rfl).trans (by simpa using (maxSpec (old x)).symm)
    have more : ∀ mid q tail, rest = mid ++ q :: tail →
        (hit q ↔ ∀ z ∈ (seen ++ [x]) ++ mid, old z < old q) := by
      intro mid q tail eq
      simpa [List.append_assoc] using hitSpec (x :: mid) q tail (by simp [eq])
    have maxMore : ∀ k, max bound (old x) < k ↔ ∀ z ∈ seen ++ [x], old z < k := by
      intro k
      simp only [Int.max_lt, maxSpec k, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨left, hx⟩ z (hz | rfl)
        · exact left z hz
        · exact hx
      · intro all
        exact ⟨fun z hz => all z (Or.inl hz), all x (Or.inr rfl)⟩
    have stepResult := ih (seen ++ [x]) (max bound (old x)) maxMore more
    by_cases yes : bound < old x
    · have m : max bound (old x) = old x := by omega
      simp [DequeHeights.scanFrom, yes, hx.mpr yes, m] at *
      exact stepResult
    · have m : max bound (old x) = bound := by omega
      have noHit : ¬ hit x := fun e => yes (hx.mp e)
      simp [DequeHeights.scanFrom, yes, noHit, m] at *
      exact stepResult

/-- For any literal deletion row and exact finite enumeration of the active
dictionary from its requested end, the computed next heights coincide with
the verified list scan. The old dictionary still includes the deleted source
in this equation, so dropping its first entry yields the next live profile. -/
theorem deletion_row_scan (qualified right : Bool) (H : History) (p : Int) (now : Nat)
    (xs : List Int) (active : ∀ z, H.before now z ↔ z ∈ p :: xs)
    (ordered : (p :: xs).Pairwise (ServingOrder right))
    (row : IsGreedyRow qualified H p now) :
    (p :: xs).map (value H (now+1)) =
      DequeHeights.scan (Int.ofNat (now+1)) ((p :: xs).map (value H now)) := by
  have one : ∀ z, value H (now+1) z =
      (if Hit qualified H p now z then Int.ofNat (now+1) else value H now z) := by
    intro z
    unfold value
    rw [latest_succ]
    by_cases h : Hit qualified H p now z
    · simp [h, (row z).mpr h]
    · have notMark : ¬ H.mark z now := fun e => h ((row z).mp e)
      simp [h, notMark]
  have hs : Hit qualified H p now p := Or.inl rfl
  have first := one p
  have tail := scan_prefix (value H now) (Hit qualified H p now) (Int.ofNat (now+1))
    xs [p] (value H now p) (by simp)
    (by
      intro mid q rest eq
      simpa using hit_after_prefix qualified right H p q now mid rest
        (by simpa [eq] using active) (by simpa [eq] using ordered))
  rw [List.map_cons, List.map_cons, DequeHeights.scan]
  congr 1
  · simpa [hs] using first
  · exact (List.map_congr_left (fun x _ => one x)).trans tail

/-- Count marked columns in a finite dictionary enumeration. -/
noncomputable def markCount (H : History) (now : Nat) (xs : List Int) : Nat :=
  (xs.filter (fun z => decide (H.mark z now))).length

theorem value_fresh_iff (H : History) (now : Nat) (z : Int) :
    value H (now+1) z = Int.ofNat (now+1) ↔ H.mark z now := by
  unfold value
  rw [latest_succ]
  split
  · simp_all
  · rename_i notMark
    have bound := latest_le H now z
    constructor
    · intro eq
      have he : latest H now z = now+1 := Int.ofNat_inj.mp eq
      omega
    · exact False.elim ∘ notMark

theorem markCount_eq_fresh_count (H : History) (now : Nat) (xs : List Int) :
    markCount H now xs = (xs.map (value H (now+1))).count (Int.ofNat (now+1)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hm : H.mark x now
    · have hf := (value_fresh_iff H now x).mpr hm
      simpa [markCount, hm, hf] using ih
    · have hf : value H (now+1) x ≠ Int.ofNat (now+1) := fun eq => hm ((value_fresh_iff H now x).mp eq)
      rw [List.map_cons, List.count_cons_of_ne hf]
      simpa [markCount, hm] using ih

/-- The exact number of geometrical touches is the cost used by the
Cartesian module. Every possible corner from another column is current,
so an active-key enumeration contains the entire row's marks. -/
theorem deletion_row_cost (qualified right : Bool) (H : History) (p : Int) (now : Nat)
    (xs : List Int) (active : ∀ z, H.before now z ↔ z ∈ p :: xs)
    (ordered : (p :: xs).Pairwise (ServingOrder right))
    (row : IsGreedyRow qualified H p now) :
    (∀ z, H.mark z now → z ∈ p :: xs) ∧
    markCount H now (p :: xs) =
      (DequeHeights.scan (Int.ofNat (now+1)) ((p :: xs).map (value H now))).count
        (Int.ofNat (now+1)) := by
  constructor
  · intro z mz
    rcases (row z).mp mz with eq | ⟨_, b, bn, _, _, zc, _⟩
    · simp [eq]
    · exact (active z).mp (zc now bn (by omega))
  · rw [markCount_eq_fresh_count, deletion_row_scan qualified right H p now xs active ordered row]

/-- Actual marks and the entire new profile of an insertion row. The fresh
source is listed first, and the previous live keys are listed from that end. -/
theorem insertion_row (qualified : Bool) (H : History) (p : Int) (now : Nat)
    (xs : List Int) (absent : ¬ H.before now p)
    (active : ∀ z, H.before now z ↔ z ∈ xs) (row : IsGreedyRow qualified H p now) :
    (∀ z, H.mark z now ↔ z = p) ∧
    (p :: xs).map (value H (now+1)) = Int.ofNat (now+1) :: xs.map (value H now) ∧
    markCount H now (p :: xs) = 1 := by
  have single : ∀ z, H.mark z now ↔ z = p := by
    intro z
    rw [row, Hit]
    simp [insert_has_no_other qualified absent]
  have fresh := (value_fresh_iff H now p).mpr ((single p).mpr rfl)
  have np : p ∉ xs := fun hm => absent ((active p).mpr hm)
  have old : ∀ z ∈ xs, value H (now+1) z = value H now z := by
    intro z hz
    have noMark : ¬ H.mark z now := by intro m; exact np ((single z).mp m ▸ hz)
    unfold value
    simp [latest_succ, noMark]
  refine ⟨single, by simp [fresh, List.map_congr_left old], ?_⟩
  have zero : (xs.filter (fun z => decide (H.mark z now))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    have neq : z ≠ p := fun eq => np (eq ▸ hz)
    simp [single, neq]
  simp [markCount, single p, zero]

end DequeGeometry
