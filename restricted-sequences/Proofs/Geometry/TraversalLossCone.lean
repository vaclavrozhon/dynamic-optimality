import Geometry.TraversalSwitchDates

/-! Receipts and two enclosing tips in the rank-time execution of genuine
Greedy split. Both initial ray thresholds may be lowered independently. -/
namespace DequeTraversal.Trace
variable {n : Nat} (A : DequeTraversal.Trace n)

/-- A receiver reads exactly the time of the previous contact. -/
theorem receipt_height {a v y} (p : A.Previous a v y) : A.before v y = DequeTraversal.stamp a := by
  rw [A.unhit_constant (t:=a+1) (by have := p.2.2.1; omega)
    (fun t ht hv => p.2.2.2 t (by omega) hv), A.stamp_of_hit p.1]

/-- The open receiver ray is free of every contact from the old row
(inclusive) to the receiver (exclusive), even if the query thresholds differ. -/
theorem receipt_cone {a v y t z} (p : A.Previous a v y) (at' : a ≤ t) (tv : t < v)
    (lo : min (A.src v) y < z) (hi : z < max (A.src v) y) : ¬ A.Hit t z := by
  intro h
  have old := A.old_stamp h tv
  have narrow := A.hit_strict_interior p.2.1 lo hi
  rw [A.receipt_height p] at narrow
  unfold DequeTraversal.stamp at *
  omega

/-- Between two hot guards an exterior scan cannot start reheating a key
whose current grade is no greater than either guard's. -/
theorem two_guard_seal {b v l y r} (ly : l < y) (yr : y < r) (bv : b ≤ v)
    (left : A.before b y ≤ A.before b l) (right : A.before b y ≤ A.before b r)
    (outside : ∀ u, b ≤ u → u ≤ v → A.Hit u y → A.src u < l ∨ r < A.src u) :
    ¬ A.Hit v y := by
  have all : ∀ j, b ≤ j → j ≤ v → ¬ A.Hit j y := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro bj jv hit
      have eq := A.unhit_constant (y:=y) bj (fun u bu uj => ih u uj bu (by omega))
      rcases outside j bj jv hit with lower|upper
      · have hot := A.before_mono bj l
        have strict := A.hit_strict_interior hit (z:=l) (by omega) (by omega)
        omega
      · have hot := A.before_mono bj r
        have strict := A.hit_strict_interior hit (z:=r) (by omega) (by omega)
        omega
  exact all v bv (by omega)

/-- Two contacts from a single date protect their entire open interval,
including keys originally cohit between the tips. -/
theorem virgin_one_date {a v l y r} (hl : A.Hit a l) (hr : A.Hit a r)
    (ly : l < y) (yr : y < r) (av : a < v)
    (outside : ∀ u, a < u → u ≤ v → A.Hit u y → A.src u < l ∨ r < A.src u) :
    ¬ A.Hit v y := by
  have cap : A.before (a+1) y ≤ DequeTraversal.stamp a := by
    by_cases hy : A.Hit a y
    · rw [A.stamp_of_hit hy]; omega
    · rw [A.no_update hy]; exact Int.le_of_lt (A.before_le_stamp a y)
  apply A.two_guard_seal ly yr (b:=a+1) (by omega)
  · simpa only [A.stamp_of_hit hl] using cap
  · simpa only [A.stamp_of_hit hr] using cap
  · intro u au uv hit; exact outside u (by omega) uv hit

/-- Two possibly differently dated enclosing tips force an inclusive
earlier contact on the very same physical target. Exteriority is only
required at prospective target contacts following the later tip. -/
theorem virgin_two_dates {g h v l y r} (hl : A.Hit g l) (hr : A.Hit h r)
    (ly : l < y) (yr : y < r) (past : max g h < v) (visit : A.Hit v y)
    (outside : ∀ u, max g h < u → u ≤ v → A.Hit u y → A.src u < l ∨ r < A.src u) :
    ∃ u, min g h ≤ u ∧ u ≤ max g h ∧ A.Hit u y := by
  by_cases existsHit : ∃ u, min g h ≤ u ∧ u ≤ max g h ∧ A.Hit u y
  · exact existsHit
  · exfalso
    let b := max g h + 1
    have silent := A.unhit_constant (t:=min g h) (u:=b) (y:=y) (by dsimp [b]; omega)
      (fun u lu ub mark => existsHit ⟨u,lu,by dsimp [b] at ub; omega,mark⟩)
    have cold := A.before_le_stamp (min g h) y
    have left := A.old_stamp hl (show g < b by dsimp [b]; omega)
    have right := A.old_stamp hr (show h < b by dsimp [b]; omega)
    apply A.two_guard_seal ly yr (b:=b) (by dsimp [b]; omega) _ _ _ visit
    · unfold DequeTraversal.stamp at *; omega
    · unfold DequeTraversal.stamp at *; omega
    · intro u bu uv hit; exact outside u (by dsimp [b] at bu; omega) uv hit

end DequeTraversal.Trace
