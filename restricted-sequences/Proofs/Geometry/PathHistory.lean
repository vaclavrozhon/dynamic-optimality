import Geometry.PathSearch
import Geometry.Trace

/-! Literal geometric points in ordinary searches on a fixed dictionary,
including an arbitrary valid geometric initial history. -/

namespace DequePathSearch

open DequeGeometry DequeHeights

attribute [local instance] Classical.propDecidable

/-- A visible column on one side of an interior query is exactly a strict
running record. The opposite half of the fixed dictionary has no effect on
this directional test. -/
private theorem rayRecord (H : History) (now : Nat) (right : Bool) (behind : List Int)
    (p : Int) (mid : List Int) (q : Int) (tail : List Int)
    (active : ∀ z, H.before now z ↔ z ∈ behind ++ (p :: mid) ++ q :: tail)
    (ordered : (behind ++ (p :: mid) ++ q :: tail).Pairwise (ServingOrder right)) :
    Hit false H p now q ↔ ∀ z ∈ p :: mid, value H now z < value H now q := by
  obtain ⟨front, after, cross⟩ := List.pairwise_append.mp ordered
  obtain ⟨_, inside, across⟩ := List.pairwise_append.mp front
  have pc := (active p).mpr (by simp)
  have qc := (active q).mpr (by simp)
  have pq' := cross p (by simp) q (by simp)
  have pq : p ≠ q := by intro eq; subst q; exact Int.lt_irrefl _ pq'
  have recEq : Hit false H p now q ↔ Record H p q now (latest H now) := by
    simp [Hit, Ne.symm pq, stair_iff_strict_latest false H p q now pc]
  rw [recEq]
  constructor
  · rintro ⟨_, _, rec⟩ z hz
    have zq := cross z (by simp [hz]) q (by simp)
    have pz : keyCoordinate right p ≤ keyCoordinate right z := by
      rcases List.mem_cons.mp hz with rfl | mem
      · exact Int.le_refl _
      · exact Int.le_of_lt ((List.pairwise_cons.mp inside).1 z mem)
    have zneq : z ≠ q := by intro eq; subst q; exact Int.lt_irrefl _ zq
    have bw := (between_oriented right p q z).mpr (Or.inl ⟨pz, Int.le_of_lt zq⟩)
    have lt := rec z ((active z).mpr (List.mem_append_left _ (List.mem_append_right _ hz))) bw zneq
    unfold value
    omega
  · intro hits
    refine ⟨pq, qc, ?_⟩
    intro z hz bw zneq
    have present := (active z).mp hz
    simp only [List.mem_append] at present
    have between := (between_oriented right p q z).mp bw
    unfold Between at between
    rcases present with (before | closer) | rest
    · have zp := across z before p (by simp)
      unfold ServingOrder at zp pq'
      omega
    · have s := hits z closer
      unfold value at s
      omega
    · rcases List.mem_cons.mp rest with rfl | mem
      · exact False.elim (zneq rfl)
      · have qz := (List.pairwise_cons.mp after).1 z mem
        unfold ServingOrder at qz pq'
        omega

private theorem rayUpdate (H : History) (now : Nat) (right : Bool) (behind : List Int)
    (p : Int) (ray : List Int)
    (active : ∀ z, H.before now z ↔ z ∈ behind ++ p :: ray)
    (ordered : (behind ++ p :: ray).Pairwise (ServingOrder right))
    (row : IsGreedyRow false H p now) :
    ray.map (value H (now+1)) = scanFrom (Int.ofNat (now+1)) (value H now p) (ray.map (value H now)) := by
  have recorded : ∀ z, value H (now+1) z =
      if Hit false H p now z then Int.ofNat (now+1) else value H now z := by
    intro z
    unfold value
    rw [latest_succ]
    by_cases h : Hit false H p now z
    · simp [h, (row z).mpr h]
    · have no : ¬ H.mark z now := fun mark => h ((row z).mp mark)
      simp [h, no]
  refine (List.map_congr_left (fun x _ => recorded x)).trans ?_
  apply scan_prefix (value H now) (Hit false H p now) (Int.ofNat (now+1))
    ray [p] (value H now p) (by simp)
  intro mid q tail eq
  exact rayRecord H now right behind p mid q tail
    (by simpa [eq, List.append_assoc] using active)
    (by simpa [eq, List.append_assoc] using ordered)

/-- Equality of the *entire fixed dictionary* height arrays after one
ordinary query using actual historical rectangle completion. -/
theorem historical_search_row (H : History) (now : Nat) (L : List Int) (p : Int) (R : List Int)
    (dict : Dictionary H now (L ++ p :: R)) (row : IsGreedyRow false H p now) :
    searchAt (Int.ofNat (now+1)) ((L ++ p :: R).map (value H now)) L.length =
      (L ++ p :: R).map (value H (now+1)) := by
  have inward := rayUpdate H now false L p R dict.active dict.sorted row
  have revOrder : (R.reverse ++ p :: L.reverse).Pairwise (ServingOrder true) := by
    have h := (List.pairwise_reverse (R := ServingOrder true) (l := L ++ p :: R)).mpr
      (by simpa [ServingOrder, keyCoordinate] using dict.sorted)
    simpa [List.append_assoc] using h
  have revLive : ∀ z, H.before now z ↔ z ∈ R.reverse ++ p :: L.reverse := by
    intro z
    simpa [or_left_comm, or_comm, or_assoc] using dict.active z
  have outward := rayUpdate H now true R.reverse p L.reverse revLive revOrder row
  have source : value H (now+1) p = Int.ofNat (now+1) := by
    exact (value_fresh_iff H now p).mpr ((row p).mpr (Or.inl rfl))
  simp only [List.map_append, List.map_cons]
  rw [show L.length = (L.map (value H now)).length from by simp, searchAt_split]
  unfold searchRow
  rw [← List.map_reverse, ← outward, ← inward, List.map_reverse, List.reverse_reverse, source]

/-- This execution specifies the ordinary addressed ranks and time-slice
membership by direct rectangle completion. Every search (including the
last) takes place in the same enumerated dictionary. -/
inductive HistoryRun (H : History) (keys : List Int) : Nat → List Nat → Nat → Prop where
  | nil (n : Nat) : HistoryRun H keys n [] 0
  | cons {n : Nat} {qs : List Nat} {c : Nat} (L : List Int) (p : Int) (R : List Int)
      (xy : keys = L ++ p :: R) (dict : Dictionary H n keys) (row : IsGreedyRow false H p n)
      (rest : HistoryRun H keys (n+1) qs c) :
      HistoryRun H keys n (L.length :: qs) (markCount H n keys + c)

theorem HistoryRun.cost_eq {H : History} {keys : List Int} {n : Nat} {qs : List Nat} {c : Nat}
    (run : HistoryRun H keys n qs c) :
    searchCost (Int.ofNat (n+1)) (keys.map (value H n)) qs = c := by
  induction run with
  | nil => rfl
  | @cons n qs c L p R xy dict row _ ih =>
    have update : searchAt (Int.ofNat (n+1)) (keys.map (value H n)) L.length =
        keys.map (value H (n+1)) := by
      rw [xy] at dict ⊢
      exact historical_search_row H n L p R dict row
    rw [searchCost, update, ← markCount_eq_fresh_count]
    exact congrArg (markCount H n keys + ·) (by simpa using ih)

/-- Directly count literal rectangle marks on a path search permutation.
The deleting computation is the same one used in the deque theorem. -/
theorem historical_path_sandwich {H : History} {keys : List Int} {n : Nat} {rs : List Bool} {c : Nat}
    (run : HistoryRun H keys n (ranks 0 keys.length rs) c) (legal : rs.length ≤ keys.length) :
    let d := heightRunCost (keys.map (value H n)) (deletes (Int.ofNat (n+1)) rs)
    d ≤ c ∧ c ≤ d + 2*rs.length := by
  have fresh : ∀ y ∈ keys.map (value H n), y < Int.ofNat (n+1) := by
    rintro _ mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    have bound := latest_le H n x
    change (latest H n x : Int) < ((n+1 : Nat) : Int)
    omega
  have h := path_sandwich (keys.map (value H n)) (Int.ofNat (n+1)) rs fresh (by simpa using legal)
  simp only [List.length_map, run.cost_eq] at h
  exact h

theorem HistoryRun.row_support {H : History} {keys L R : List Int} {n : Nat} {p : Int}
    (xy : keys = L ++ p :: R) (dict : Dictionary H n keys) (row : IsGreedyRow false H p n) :
    keys.Nodup ∧ ∀ z, H.mark z n → z ∈ keys := by
  refine ⟨dict.sorted.imp (fun {a b} h => Int.ne_of_lt h), ?_⟩
  have pkey : p ∈ keys := by simp [xy]
  intro z h
  rcases (row z).mp h with rfl | hother
  · exact pkey
  · have hre := (stair_iff_strict_latest false H p z n ((dict.active p).mpr pkey)).mp hother
    exact (dict.active z).mp hre.2.1

private theorem frame_legal_fresh (s : Frame) (t : Int) (rs : List Bool) (good : s.Good t)
    (legal : rs.length ≤ s.active.length) :
    Fresh s.active (deletes t rs) ∧ DequeReduction.Legal s.active (deletes t rs) := by
  induction rs generalizing s t with
  | nil => exact ⟨trivial, trivial⟩
  | cons r rs ih =>
    have live : s.active ≠ [] := by intro h; simp [h] at legal
    have b := s.rowBounds t r good live
    have ⟨f, l⟩ := ih (s.step t r) (t+1) b.good (by
      rw [b.activeLength]
      simp at legal
      omega)
    rw [s.active_eq] at f l
    have oldFresh : ∀ y ∈ s.active, y < t := fun y m => good.fresh y (by simp [Frame.full, m])
    have opLegal : DequeReduction.LegalOp (endpoint r) s.active := by
      cases r <;> simpa [endpoint, DequeReduction.LegalOp] using live
    exact ⟨⟨oldFresh,f⟩,⟨opLegal,l⟩⟩

theorem deletes_legal_fresh (xs : List Int) (t : Int) (rs : List Bool)
    (fresh : ∀ y ∈ xs, y < t) (legal : rs.length ≤ xs.length) :
    Fresh xs (deletes t rs) ∧ DequeReduction.Legal xs (deletes t rs) := by
  let s : Frame := ⟨[],xs,[]⟩
  have g : s.Good t := ⟨trivial, trivial, by simpa [s, Frame.full] using fresh⟩
  exact frame_legal_fresh s t rs g legal

@[simp] theorem deletes_length (t : Int) (rs : List Bool) : (deletes t rs).length = rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih => simp [deletes, ih]

/-- A uniform linear height-program bound implies the same-algorithm path
conjecture for the original geometric Greedy mark count. -/
theorem path_linear_of_deletes (A B : Nat)
    (bound : ∀ xs t rs, Fresh xs (deletes t rs) → DequeReduction.Legal xs (deletes t rs) →
      heightRunCost xs (deletes t rs) ≤ A*xs.length + B*rs.length)
    {H : History} {keys : List Int} {n : Nat} {rs : List Bool} {c : Nat}
    (run : HistoryRun H keys n (ranks 0 keys.length rs) c) (legal : rs.length ≤ keys.length) :
    c ≤ A*keys.length + (B+2)*rs.length := by
  let xs := keys.map (value H n)
  have fresh : ∀ y ∈ xs, y < Int.ofNat (n+1) := by
    rintro _ mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    have bound := latest_le H n x
    change (latest H n x : Int) < ((n+1 : Nat) : Int)
    omega
  obtain ⟨f,l⟩ := deletes_legal_fresh xs (Int.ofNat (n+1)) rs fresh (by simpa [xs] using legal)
  have h := bound xs _ rs f l
  have hc := (historical_path_sandwich run legal).2
  change c ≤ heightRunCost xs _ + _ at hc
  calc
    c ≤ A*xs.length + B*rs.length + 2*rs.length := by omega
    _ = A*keys.length + (B+2)*rs.length := by simp [xs,Nat.add_mul,Nat.add_assoc]

end DequePathSearch
