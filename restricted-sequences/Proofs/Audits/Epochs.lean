import Geometry.Trace

/-! Convert a local bounded-horizon estimate into a uniform bound on the
original greedy height execution from an arbitrary initial list. The
chronological subdivision is chosen here. -/

namespace DequeEpoch
open DequeHeights DequeReduction

private theorem from_length (t b : Int) (xs : List Int) :
    (scanFrom t b xs).length=xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => by_cases hit : b<x <;> simp [scanFrom,hit,ih]

theorem scan_length (t : Int) (xs : List Int) : (scan t xs).length=xs.length := by
  cases xs <;> simp [scan,from_length]

theorem step_size (t : Int) (op : Operation) (xs : List Int) :
    (heightStep t op xs).length≤xs.length+1 := by
  cases op <;> simp [heightStep,scan_length] <;> omega

theorem run_size (xs : List Int) (p : Program) :
    (heightRun xs p).length≤xs.length+p.length := by
  induction p generalizing xs with
  | nil => simp [heightRun]
  | cons a q ih =>
    obtain ⟨t,op⟩ := a
    have previous := step_size t op xs
    have rest := ih (heightStep t op xs)
    simp only [heightRun,List.length_cons]; omega

theorem small_cost (t : Int) (op : Operation) (xs : List Int) (small : xs.length<8) :
    heightCost t op xs≤8 := by
  cases op with
  | pushL | pushR => change 1≤8; decide
  | popL => exact Nat.le_trans (List.count_le_length ..) (by rw [scan_length]; omega)
  | popR => exact Nat.le_trans (List.count_le_length ..) (by rw [scan_length,List.length_reverse]; omega)

theorem cost_append (xs : List Int) (p q : Program) :
    heightRunCost xs (p++q)=heightRunCost xs p+heightRunCost (heightRun xs p) q := by
  induction p generalizing xs with
  | nil => simp [heightRunCost,heightRun]
  | cons a p ih =>
    obtain ⟨t,op⟩ := a
    simp [heightRunCost,heightRun,ih,Nat.add_assoc]

private theorem split_valid (xs : List Int) (p q : Program)
    (fresh : Fresh xs (p++q)) (legal : Legal xs (p++q)) :
    Fresh xs p ∧ Legal xs p ∧ Fresh (heightRun xs p) q ∧ Legal (heightRun xs p) q := by
  induction p generalizing xs with
  | nil => exact ⟨trivial,trivial,fresh,legal⟩
  | cons a p ih =>
    obtain ⟨t,op⟩ := a
    have next := ih (heightStep t op xs) fresh.2 legal.2
    exact ⟨⟨fresh.1,next.1⟩,⟨legal.1,next.2.1⟩,next.2.2⟩

/-- On a large deque the local estimate is needed only over a word no
longer than a quarter of its starting size. Freshness and legality are
the predicates of the literal two-ended height simulator. -/
def LocalBound (D : Nat) : Prop := ∀xs : List Int, ∀p : Program,
  Fresh xs p → Legal xs p → 8≤xs.length → p.length≤xs.length/4 →
  heightRunCost xs p≤D*xs.length

private theorem by_length (D : Nat) (localBound : LocalBound D) (m : Nat) :
    ∀xs : List Int, ∀p : Program, p.length=m → Fresh xs p → Legal xs p →
    heightRunCost xs p≤D*xs.length+(9*D+8)*p.length := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro xs p size fresh legal
    by_cases large : 8≤xs.length
    · by_cases finalEpoch : p.length≤xs.length/4
      · have done := localBound xs p fresh legal large finalEpoch
        omega
      · let q := xs.length/4
        let first := p.take q
        let rest := p.drop q
        let y := heightRun xs first
        have split : first++rest=p := List.take_append_drop _ _
        have full : first.length=q := by simp [first,Nat.min_eq_left (by dsimp [q]; omega : q≤p.length)]
        have restSize : rest.length=p.length-q := by simp [rest]
        have quota : 0<q ∧ xs.length≤8*q := by dsimp [q]; omega
        have sub := split_valid xs first rest (split ▸ fresh) (split ▸ legal)
        have fee := localBound xs first sub.1 sub.2.1 large (by rw [full]; exact Nat.le_refl _)
        have tail := ih rest.length (by omega) y rest rfl sub.2.2.1 sub.2.2.2
        have growth : y.length≤xs.length+q := by simpa [y,full] using run_size xs first
        have pay := Nat.mul_le_mul_left D quota.2
        have allowance := Nat.mul_le_mul_left D growth
        rw [Nat.mul_add] at allowance
        have feeQ : D*(8*q)=8*(D*q) := by ac_rfl
        rw [feeQ] at pay
        have cost := cost_append xs first rest
        rw [split] at cost
        have len : rest.length+q=p.length := by omega
        have tally : (9*D+8)*rest.length+(9*D+8)*q=(9*D+8)*p.length := by rw [←Nat.mul_add,len]
        have extra : (9*D+8)*q=9*(D*q)+8*q := by rw [Nat.add_mul,Nat.mul_assoc]
        change heightRunCost xs p=heightRunCost xs first+heightRunCost y rest at cost
        omega
    · cases p with
      | nil => simp [heightRunCost]
      | cons a rest =>
        obtain ⟨t,op⟩ := a
        have step := small_cost t op xs (by omega)
        have grow := Nat.mul_le_mul_left D (step_size t op xs)
        rw [Nat.mul_succ] at grow
        have tail := ih rest.length (by simp at size; omega) (heightStep t op xs) rest rfl fresh.2 legal.2
        simp only [heightRunCost,List.length_cons,Nat.mul_succ]
        omega

/-- A full large epoch charges at most 8D times its own update length.
The initial-size term pays any short last epoch. -/
theorem arbitrary_height_cost (D : Nat) (localBound : LocalBound D) (xs : List Int) (p : Program)
    (fresh : Fresh xs p) (legal : Legal xs p) :
    heightRunCost xs p≤D*xs.length+(9*D+8)*p.length :=
  by_length D localBound p.length xs p rfl fresh legal

end DequeEpoch

namespace DequeGeometry

/-- From the local quarter-length bound to the size of the exact coordinate
set in an actual geometric Greedy deque history, allowing arbitrary initial
priorities, a partial final epoch, and either dynamic insertion convention. -/
theorem geometric_cost_of_local (D : Nat) (localBound : DequeEpoch.LocalBound D)
    {qualified : Bool} {H : History} {n : Nat} {xs : List Int}
    {p : DequeHeights.Program} {cost : Nat}
    (trace : Trace qualified H n xs p cost) (dict : Dictionary H n xs) :
    cost≤D*xs.length+(9*D+8)*p.length := by
  obtain ⟨fr,legal,eq⟩ := trace.height_program dict
  have bound := DequeEpoch.arbitrary_height_cost D localBound (xs.map (value H n)) p fr legal
  simpa only [eq,List.length_map] using bound

theorem marked_points_of_local (D : Nat) (localBound : DequeEpoch.LocalBound D)
    {qualified : Bool} {H : History} {n : Nat} {xs : List Int}
    {p : DequeHeights.Program} {cost : Nat}
    (trace : Trace qualified H n xs p cost) (dict : Dictionary H n xs) :
    ∃ points : List (Nat×Int), points.Nodup ∧ points.length≤D*xs.length+(9*D+8)*p.length ∧
      ∀j z,(j,z)∈points↔n≤j ∧ j<n+p.length ∧ H.mark z j := by
  obtain ⟨points,distinct,length,exactly⟩ := trace.mark_cardinality dict
  exact ⟨points,distinct,length ▸ geometric_cost_of_local D localBound trace dict,exactly⟩

end DequeGeometry
