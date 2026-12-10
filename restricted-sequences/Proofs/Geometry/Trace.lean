import Geometry.Scan
import Reduction

/-! From an actual sequence of historical geometric rows to the existing
full-program height, legality and freshness predicates. The only global input
is the starting ordered set of live keys. Later domains, sortedness and all
state/cost identities are derived one request at a time.
-/

namespace DequeGeometry

open DequeHeights

/-- A finite list enumerating the live dictionary in ordinary increasing order. -/
structure Dictionary (H : History) (n : Nat) (ks : List Int) : Prop where
  active : ∀ z, H.before n z ↔ z ∈ ks
  sorted : ks.Pairwise (· < ·)

/-- Coordinate-level description of one physical deque operation. Its result
depends only on the keys; it contains no conditions on heights or marks. -/
inductive Change : Operation → Int → List Int → List Int → Prop where
  | pushL (p : Int) (xs : List Int) (endKey : ∀ x ∈ xs, p < x) :
    Change .pushL p xs (p :: xs)
  | pushR (p : Int) (xs : List Int) (endKey : ∀ x ∈ xs, x < p) :
    Change .pushR p xs (xs ++ [p])
  | popL (p : Int) (xs : List Int) : Change .popL p (p :: xs) xs
  | popR (p : Int) (xs : List Int) : Change .popR p (xs ++ [p]) xs

def nextDomain (op : Operation) (p : Int) (alive : Keys) (z : Int) : Prop :=
  match op with
  | .pushL | .pushR => z = p ∨ alive z
  | .popL | .popR => z ≠ p ∧ alive z

/-- These two independent assertions connect the input request to history:
it updates the actual set by the stated key, and its actual marks come from
the source's historical geometric stair. -/
structure ActualRow (qualified : Bool) (H : History) (n : Nat) (op : Operation)
    (p : Int) (xs ys : List Int) : Prop where
  change : Change op p xs ys
  dictionary : ∀ z, H.before (n+1) z ↔ nextDomain op p (H.before n) z
  greedy : IsGreedyRow qualified H p n

private theorem pop_mem (p z : Int) (xs : List Int) (np : p ∉ xs) :
    (z ≠ p ∧ (z = p ∨ z ∈ xs)) ↔ z ∈ xs := by
  constructor
  · rintro ⟨ne, eq | mem⟩
    · exact False.elim (ne eq)
    · exact mem
  · intro m
    exact ⟨fun eq => np (eq ▸ m), Or.inr m⟩

theorem ActualRow.next {qualified : Bool} {H : History} {n : Nat} {op : Operation}
    {p : Int} {xs ys : List Int} (row : ActualRow qualified H n op p xs ys)
    (D : Dictionary H n xs) : Dictionary H (n+1) ys := by
  obtain ⟨ch, update, _⟩ := row
  cases ch with
  | pushL p xs low =>
    exact ⟨fun z => by simpa [nextDomain, D.active] using update z,
      List.pairwise_cons.mpr ⟨low, D.sorted⟩⟩
  | pushR p xs high =>
    refine ⟨fun z => by simpa [nextDomain, D.active, Or.comm] using update z, ?_⟩
    apply List.pairwise_append.mpr
    exact ⟨D.sorted, by simp, fun a ha b hb => by simpa using (List.mem_singleton.mp hb ▸ high a ha)⟩
  | popL p ys =>
    obtain ⟨low, sort⟩ := List.pairwise_cons.mp D.sorted
    have np : p ∉ ys := fun m => Int.lt_irrefl _ (low p m)
    refine ⟨?_, sort⟩
    intro z
    simpa [nextDomain, D.active, pop_mem p z ys np] using update z
  | popR p ys =>
    obtain ⟨sort, _, high⟩ := List.pairwise_append.mp D.sorted
    have np : p ∉ ys := fun m => Int.lt_irrefl _ (high p m p (by simp))
    refine ⟨?_, sort⟩
    intro z
    rw [update z]
    simpa [nextDomain, D.active, Or.comm] using pop_mem p z ys np

/-- Insertion rows can mark the newly inserted source. Deletion rows can
mark any of the entries of the old dictionary, including the deleted key. -/
def rowKeys (op : Operation) (source : Int) (xs : List Int) : List Int :=
  match op with
  | .pushL | .pushR => source :: xs
  | .popL | .popR => xs

theorem reverse_dictionary {H : History} {n : Nat} {p : Int} {xs : List Int}
    (D : Dictionary H n (xs ++ [p])) :
    (∀ z, H.before n z ↔ z ∈ p :: xs.reverse) ∧
      (p :: xs.reverse).Pairwise (ServingOrder true) := by
  have rev := (List.pairwise_reverse (R := ServingOrder true) (l := xs ++ [p])).mpr
    (by simpa [ServingOrder, keyCoordinate] using D.sorted)
  refine ⟨fun z => by simpa [Or.comm] using D.active z, by simpa using rev⟩

@[simp] theorem markCount_reverse (H : History) (n : Nat) (xs : List Int) :
    markCount H n xs.reverse = markCount H n xs := by simp [markCount, List.filter_reverse]

structure RowSim (H : History) (n : Nat) (op : Operation) (p : Int)
    (xs ys : List Int) : Prop where
  state : heightStep (Int.ofNat (n+1)) op (xs.map (value H n)) = ys.map (value H (n+1))
  cost : heightCost (Int.ofNat (n+1)) op (xs.map (value H n)) = markCount H n (rowKeys op p xs)
  legal : DequeReduction.LegalOp op (xs.map (value H n))
  support : ∀ z, H.mark z n → z ∈ rowKeys op p xs

theorem ActualRow.simulates {qualified : Bool} {H : History} {n : Nat} {op : Operation}
    {p : Int} {xs ys : List Int} (row : ActualRow qualified H n op p xs ys)
    (D : Dictionary H n xs) : RowSim H n op p xs ys := by
  obtain ⟨ch, _, g⟩ := row
  cases ch with
  | pushL p xs low =>
    have np : ¬ H.before n p := fun a => Int.lt_irrefl _ (low p ((D.active p).mp a))
    obtain ⟨single, st, ct⟩ := insertion_row qualified H p n xs np D.active g
    exact ⟨st.symm, ct.symm, trivial, fun z m => by simp [rowKeys, (single z).mp m]⟩
  | pushR p xs high =>
    have np : ¬ H.before n p := fun a => Int.lt_irrefl _ (high p ((D.active p).mp a))
    obtain ⟨single, st, ct⟩ := insertion_row qualified H p n xs np D.active g
    obtain ⟨newp, survivors⟩ := List.cons.inj st
    refine ⟨?_, ct.symm, trivial, fun z m => by simp [rowKeys, (single z).mp m]⟩
    simp [heightStep, newp, survivors]
  | popL p ys =>
    have so : (p :: ys).Pairwise (ServingOrder false) := D.sorted
    have st := deletion_row_scan qualified false H p n ys D.active so g
    obtain ⟨cov, ct⟩ := deletion_row_cost qualified false H p n ys D.active so g
    exact ⟨congrArg List.tail st.symm, ct.symm, List.cons_ne_nil _ _, cov⟩
  | popR p ys =>
    obtain ⟨act, so⟩ := reverse_dictionary D
    have st := deletion_row_scan qualified true H p n ys.reverse act so g
    obtain ⟨cov, ct⟩ := deletion_row_cost qualified true H p n ys.reverse act so g
    have rewriteScan : scan (Int.ofNat (n+1)) ((ys ++ [p]).map (value H n)).reverse =
        (p :: ys.reverse).map (value H (n+1)) := by
      simpa [List.map_reverse] using st.symm
    have sameCount : markCount H n (p :: ys.reverse) = markCount H n (ys ++ [p]) := by
      simpa using markCount_reverse H n (ys ++ [p])
    refine ⟨?_, ?_, ?_, fun z m => by simpa [rowKeys, Or.comm] using cov z m⟩
    · change ((scan _ _).tail).reverse = _
      rw [rewriteScan]
      simp [List.map_reverse]
    · simpa [heightCost, List.map_reverse, rowKeys, sameCount] using ct.symm
    · simp [DequeReduction.LegalOp]

/-- Encodes a mixed geometric history. Its numeric index counts the actual
marks in each row's finite domain, prior to proving any relation to heights. -/
inductive Trace (qualified : Bool) (H : History) : Nat → List Int → Program → Nat → Prop where
  | done (n ks) : Trace qualified H n ks [] 0
  | cons {n xs ys op p P c} (row : ActualRow qualified H n op p xs ys)
      (rest : Trace qualified H (n+1) ys P c) :
    Trace qualified H n xs ((Int.ofNat (n+1),op) :: P) (markCount H n (rowKeys op p xs) + c)

/-- A full mixed geometric trace, including all repeated coordinates and
historical points, satisfies exactly the three inputs used for physical
replay. Its total historical mark count equals the height-run cost. -/
theorem Trace.height_program {qualified : Bool} {H : History} {n : Nat} {xs : List Int}
    {P : Program} {c : Nat} (run : Trace qualified H n xs P c) (D : Dictionary H n xs) :
    Fresh (xs.map (value H n)) P ∧ DequeReduction.Legal (xs.map (value H n)) P ∧
    heightRunCost (xs.map (value H n)) P = c := by
  induction run with
  | done => exact ⟨trivial, trivial, rfl⟩
  | @cons n xs ys op p P c row _ ih =>
    obtain ⟨fr, le, co⟩ := ih (row.next D)
    obtain ⟨st, ct, lg, _⟩ := row.simulates D
    have fresh : ∀ x ∈ xs.map (value H n), x < Int.ofNat (n+1) := by
      rintro x hx
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
      have := latest_le H n z
      change (latest H n z : Int) < (↑(n+1 : Nat) : Int)
      omega
    exact ⟨⟨fresh, st ▸ fr⟩, ⟨lg, st ▸ le⟩, by rw [heightRunCost, st, ct, co]⟩

theorem rowKeys_nodup {qualified : Bool} {H : History} {n : Nat} {op : Operation}
    {p : Int} {xs ys : List Int} (row : ActualRow qualified H n op p xs ys)
    (D : Dictionary H n xs) : (rowKeys op p xs).Nodup := by
  have old : xs.Nodup := D.sorted.imp (fun {a b} h => Int.ne_of_lt h)
  cases row.change with
  | pushL p xs low =>
    exact List.nodup_cons.mpr ⟨fun m => Int.lt_irrefl _ (low p m), old⟩
  | pushR p xs high =>
    exact List.nodup_cons.mpr ⟨fun m => Int.lt_irrefl _ (high p m), old⟩
  | popL | popR => exact old

attribute [local instance] Classical.propDecidable

noncomputable def rowPoints (H : History) (n : Nat) (ks : List Int) :
    List (Nat × Int) := (ks.filter (fun z => decide (H.mark z n))).map (n, ·)

theorem point_mem {H : History} {n j : Nat} {ks : List Int} {z : Int}
    (sup : ∀ z, H.mark z n → z ∈ ks) :
    (j,z) ∈ rowPoints H n ks ↔ j = n ∧ H.mark z n := by
  constructor
  · rintro hm
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨rfl, of_decide_eq_true (List.mem_filter.mp hx).2⟩
  · rintro ⟨rfl, hz⟩
    exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨sup z hz, decide_eq_true hz⟩, rfl⟩

theorem point_nodup {H : History} {n : Nat} {ks : List Int} (nd : ks.Nodup) :
    (rowPoints H n ks).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.filter
  exact nd.imp (fun {a b} ne eq => ne (Prod.mk.inj eq).2)

/-- The numeric cost is independently the cardinality of *all* historical
geometric points on the requested rows, including the newly inserted points.
The witnessing list counts each coordinate-time pair exactly once. -/
theorem Trace.mark_cardinality {qualified : Bool} {H : History} {n : Nat} {xs : List Int}
    {P : Program} {c : Nat} (run : Trace qualified H n xs P c) (D : Dictionary H n xs) :
    ∃ points : List (Nat × Int), points.Nodup ∧ points.length = c ∧
      ∀ j z, (j,z) ∈ points ↔ n ≤ j ∧ j < n + P.length ∧ H.mark z j := by
  induction run with
  | done => exact ⟨[], by simp, rfl, by simp; omega⟩
  | @cons n xs ys op p P c row _ ih =>
    obtain ⟨later, nd, len, spec⟩ := ih (row.next D)
    have sup := (row.simulates D).support
    let first := rowPoints H n (rowKeys op p xs)
    have mem : ∀ j z, (j,z) ∈ first ↔ j = n ∧ H.mark z n := fun _ _ => point_mem sup
    refine ⟨first ++ later, ?_, ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨point_nodup (rowKeys_nodup row D), nd, ?_⟩
      rintro ⟨j,z⟩ hfirst ⟨k,w⟩ hlast he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have := ((mem j z).mp hfirst).1
      have := ((spec j z).mp hlast).1
      omega
    · simp [first, rowPoints, markCount, len]
    · intro j z
      rw [List.mem_append, mem, spec]
      simp only [List.length_cons]
      constructor
      · rintro (⟨rfl,h⟩ | ⟨a,b,h⟩)
        · exact ⟨by omega, by omega, h⟩
        · exact ⟨by omega, by omega, h⟩
      · rintro ⟨a,b,h⟩
        by_cases eq : j = n
        · exact Or.inl ⟨eq, eq ▸ h⟩
        · exact Or.inr ⟨by omega, by omega, h⟩

end DequeGeometry
