import Geometry.GeneralLinear

/-! Construct an actual history, row by row, starting with the prescribed
past and a keyed legal deque word. The construction uses the historical
rectangle rule at the incoming prefix. Its outputs include the point set
and the unconditional cost bound. -/

namespace DequeGeometry
open DequeHeights

structure SamePast (n : Nat) (H G : History) : Prop where
  domain : ∀t, t≤n → ∀z, H.before t z ↔ G.before t z
  marks : ∀t, t<n → ∀z, H.mark z t ↔ G.mark z t

theorem SamePast.refl (n : Nat) (H : History) : SamePast n H H :=
  ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem SamePast.restrict {n m : Nat} {H G : History} (e : SamePast n H G) (mn : m≤n) :
    SamePast m H G :=
  ⟨fun _ le => e.domain _ (Nat.le_trans le mn),fun _ lt => e.marks _ (Nat.lt_of_lt_of_le lt mn)⟩

theorem SamePast.trans {n : Nat} {H G J : History} (a : SamePast n H G) (b : SamePast n G J) :
    SamePast n H J :=
  ⟨fun t h z => (a.domain t h z).trans (b.domain t h z),
   fun t h z => (a.marks t h z).trans (b.marks t h z)⟩

theorem SamePast.latest_eq {n : Nat} {H G : History} (e : SamePast n H G) :
    ∀ x, latest H n x = latest G n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x
    classical
    rw [latest_succ,latest_succ]
    by_cases h : H.mark x n
    · simp [h,(e.marks n (by omega) x).mp h]
    · have ng : ¬ G.mark x n := fun hg => h ((e.marks n (by omega) x).mpr hg)
      simp [h,ng,ih (e.restrict (by omega))]

theorem SamePast.dictionary {n : Nat} {H G : History} {ks : List Int}
    (e : SamePast n H G) (d : Dictionary H n ks) : Dictionary G n ks :=
  ⟨fun z => (e.domain n (Nat.le_refl _) z).symm.trans (d.active z),d.sorted⟩

theorem SamePast.hit {n : Nat} {H G : History} (e : SamePast n H G)
    (q : Bool) (p z : Int) : Hit q H p n z ↔ Hit q G p n z := by
  have live := e.domain n (Nat.le_refl _)
  by_cases hp : H.before n p
  · have gp := (live p).mp hp
    simp only [Hit,stair_iff_strict_latest q H p z n hp,stair_iff_strict_latest q G p z n gp,
      Record,live,e.latest_eq]
  · have gp : ¬ G.before n p := fun hg => hp ((live p).mpr hg)
    simp [Hit,insert_has_no_other q hp,insert_has_no_other q gp]

private theorem form {A : Keys} {op : Operation} {p : Int} {xs ys : List Int}
    (source : Change op p xs ys) (sorted : xs.Pairwise (· < ·)) (active : ∀z,A z↔z∈xs) :
    Row A (fun z=>z∈ys) ∧ (∀z,z∈ys↔nextDomain op p A z) := by
  cases source with
  | pushL _ _ low =>
    have absent : ¬ A p := fun atX => Int.lt_irrefl _ (low p ((active _).mp atX))
    have extreme : Extreme A p := Or.inl (fun z hz => Int.le_of_lt (low z ((active _).mp hz)))
    have dom : ∀z,z∈p::xs↔z=p ∨ A z := by intro z; simp [active]
    exact ⟨.insert p absent extreme dom,dom⟩
  | pushR _ _ high =>
    have absent : ¬ A p := fun atX => Int.lt_irrefl _ (high p ((active _).mp atX))
    have extreme : Extreme A p := Or.inr (fun z hz => Int.le_of_lt (high z ((active _).mp hz)))
    have dom : ∀z,z∈xs++[p]↔z=p ∨ A z := by intro z; simp [active,Or.comm]
    exact ⟨.insert p absent extreme dom,dom⟩
  | popL _ _ =>
    have lows := (List.pairwise_cons.mp sorted).1
    have present : A p := (active _).mpr (by simp)
    have extreme : Extreme A p := Or.inl (fun z hz => by
      rcases List.mem_cons.mp ((active _).mp hz) with rfl|h
      · exact Int.le_refl _
      · exact Int.le_of_lt (lows z h))
    have dom : ∀z,z∈ys↔z≠p ∧ A z := by
      intro z
      constructor
      · intro h; exact ⟨Int.ne_of_gt (lows z h),(active _).mpr (List.mem_cons_of_mem _ h)⟩
      · rintro ⟨ne,ha⟩; exact (List.mem_cons.mp ((active _).mp ha)).resolve_left ne
    exact ⟨.delete p present extreme dom,dom⟩
  | popR _ _ =>
    have high := (List.pairwise_append.mp sorted).2.2
    have present : A p := (active _).mpr (by simp)
    have mem : ∀z,A z↔z∈ys ∨ z=p := by intro z; simp [active]
    have extreme : Extreme A p := Or.inr (fun z hz => by
      rcases (mem z).mp hz with h|rfl
      · exact Int.le_of_lt (high z h p (by simp))
      · exact Int.le_refl _)
    have dom : ∀z,z∈ys↔z≠p ∧ A z := by
      intro z
      constructor
      · intro h; exact ⟨Int.ne_of_lt (high z h p (by simp)),(mem _).mpr (Or.inl h)⟩
      · rintro ⟨ne,ha⟩; exact ((mem _).mp ha).resolve_right ne
    exact ⟨.delete p present extreme dom,dom⟩

private theorem legal_mark {q : Bool} {H : History} {n : Nat} {xs ys : List Int} {op : Operation}
    {p z : Int} (dict : Dictionary H n xs) (change : Change op p xs ys)
    (selected : Hit q H p n z) : H.before n z ∨ z∈ys := by
  rcases selected with rfl | ⟨_,b,bn,_,_,alive,_⟩
  · cases change with
    | pushL | pushR => exact Or.inr (by simp)
    | popL | popR => exact Or.inl ((dict.active _).mpr (by simp))
  · exact Or.inl (alive n bn (Nat.le_refl _))

/-- Extend a fixed past by one simultaneous historical-stair row.
The next dictionary may implement an update or a nondeleting query. -/
theorem append_stair (q : Bool) (H : History) (n : Nat) {ys : List Int} {p : Int}
    (transition : Row (H.before n) (fun z=>z∈ys))
    (visible : ∀z, Hit q H p n z → H.before n z ∨ z∈ys)
    (born : ∀z, ¬H.before n z → z∈ys → z=p) :
    ∃G : History, SamePast n H G ∧ (∀z,G.before (n+1) z ↔ z∈ys) ∧ IsGreedyRow q G p n := by
  let domain := fun t z => if t≤n then H.before t z else z∈ys
  let marks := fun z t => if t<n then H.mark z t else t=n ∧ Hit q H p n z
  let G : History := {
    before := domain
    mark := marks
    row := by
      intro t
      rcases Nat.lt_trichotomy t n with old|rfl|later
      · simpa [domain,Nat.le_of_lt old,show t+1≤n by omega] using H.row t
      · simpa [domain,show ¬t+1≤t by omega] using transition
      · apply Row.idle; intro z; simp [domain,show ¬t≤n by omega,show ¬t+1≤n by omega]
    mark_valid := by
      intro z t atRow
      rcases Nat.lt_trichotomy t n with old|rfl|later
      · have prev : H.mark z t := by simpa [marks,old] using atRow
        simpa [domain,Nat.le_of_lt old,show t+1≤n by omega] using H.mark_valid z t prev
      · have cur : Hit q H p t z := by simpa [marks] using atRow
        simpa [domain,show ¬t+1≤t by omega] using visible _ cur
      · simp [marks,show ¬t<n by omega,show t≠n by omega] at atRow
    birth_marked := by
      intro z t absent present
      rcases Nat.lt_trichotomy t n with old|rfl|later
      · simp [domain,Nat.le_of_lt old] at absent
        simp [domain,show t+1≤n by omega] at present
        simpa [marks,old] using H.birth_marked z t absent present
      · have absent' : ¬ H.before t z := by simpa [domain] using absent
        have h : z∈ys := by simpa [domain,show ¬t+1≤t by omega] using present
        have source := born z absent' h
        simp [marks,Hit,source]
      · simp [domain,show ¬t≤n by omega] at absent
        simp [domain,show ¬t+1≤n by omega] at present
        exact False.elim (absent present) }
  have past : SamePast n H G := by
    exact ⟨fun t ht z => by simp [G,domain,ht],fun t ht z => by simp [G,marks,ht]⟩
  refine ⟨G,past,?_,?_⟩
  · intro z; simp [G,domain,show ¬n+1≤n by omega]
  · intro z; simpa [G,marks] using past.hit q p z

/-- Append an ordinary search on any live key, leaving the whole dictionary in place. -/
theorem append_search (q : Bool) (H : History) (n : Nat) {p : Int} {xs : List Int}
    (D : Dictionary H n xs) (live : p∈xs) :
    ∃G, SamePast n H G ∧ (∀z,G.before (n+1) z ↔ G.before n z) ∧ IsGreedyRow q G p n := by
  have stable : Row (H.before n) (fun z => z∈xs) := Row.idle (fun z => (D.active z).symm)
  have vis : ∀z,Hit q H p n z → H.before n z ∨ z∈xs := by
    intro z picked
    rcases picked with rfl|⟨_,b,bn,_,_,active,_⟩
    · exact Or.inr live
    · exact Or.inl (active n bn (Nat.le_refl _))
  have birth : ∀z, ¬H.before n z → z∈xs → z=p := fun z no h => False.elim (no ((D.active z).mpr h))
  obtain ⟨G,past,out,marks⟩ := append_stair q H n stable vis birth
  exact ⟨G,past,fun z => ((out z).trans (D.active z).symm).trans (past.domain n (Nat.le_refl _) z),marks⟩

/-- Append a true update; later slots remain idle until extended. -/
theorem append_row (q : Bool) (H : History) (n : Nat) {xs ys : List Int}
    {op : Operation} {p : Int} (dict : Dictionary H n xs) (change : Change op p xs ys) :
    ∃G : History, SamePast n H G ∧ ActualRow q G n op p xs ys := by
  have edge := form change dict.sorted dict.active
  have born : ∀z, ¬H.before n z → z∈ys → z=p := by
    intro z absent hz
    have into := (edge.2 z).mp hz
    cases op <;> simp_all [nextDomain]
  obtain ⟨G,past,newDomain,row⟩ :=
    append_stair q H n edge.1 (fun _ => legal_mark dict change) born
  refine ⟨G,past,change,?_,row⟩
  intro z
  rw [newDomain z,edge.2 z]
  cases op <;> simp [nextDomain,past.domain n (Nat.le_refl _)]

/-- The underlying input supplies key values and endpoint legality only. -/
inductive LegalKeys : List Int → List (Operation × Int) → Prop where
  | nil (xs : List Int) : LegalKeys xs []
  | cons {xs ys : List Int} {op : Operation} {p : Int} {rest : List (Operation × Int)}
      (step : Change op p xs ys) (tail : LegalKeys ys rest) :
      LegalKeys xs ((op,p)::rest)

def keyProgram : Nat → List (Operation × Int) → Program
  | _, [] => []
  | n, (op,_)::rest => (Int.ofNat (n+1),op)::keyProgram (n+1) rest

@[simp] theorem keyProgram_length (n : Nat) (w : List (Operation × Int)) :
    (keyProgram n w).length=w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih => cases a; simp [keyProgram,ih]

theorem actual_transport {q : Bool} {H G : History} {n : Nat} {xs ys : List Int}
    {op : Operation} {p : Int} (same : SamePast (n+1) H G) (row : ActualRow q H n op p xs ys) :
    ActualRow q G n op p xs ys := by
  refine ⟨row.change,?_,?_⟩
  · intro z
    rw [←same.domain (n+1) (Nat.le_refl _) z,row.dictionary]
    cases op <;> simp [nextDomain,same.domain n (by omega)]
  · intro z
    exact ((same.marks n (by omega) z).symm.trans (row.greedy z)).trans
      ((same.restrict (show n≤n+1 by omega)).hit q p z)

/-- Preserve the input coordinate along with the operation at each row. -/
inductive KeyExecution (q : Bool) (H : History) :
    Nat → List Int → List (Operation × Int) → Prop where
  | done (n : Nat) (xs : List Int) : KeyExecution q H n xs []
  | cons {n : Nat} {xs ys : List Int} {op : Operation} {p : Int} {rest : List (Operation × Int)}
      (actual : ActualRow q H n op p xs ys) (tail : KeyExecution q H (n+1) ys rest) :
      KeyExecution q H n xs ((op,p)::rest)

theorem KeyExecution.as_trace {q : Bool} {H : History} {n : Nat} {xs : List Int}
    {w : List (Operation × Int)} (run : KeyExecution q H n xs w) :
    ∃ cost, Trace q H n xs (keyProgram n w) cost := by
  induction run with
  | done => exact ⟨0,.done ..⟩
  | cons row _ ih =>
    obtain ⟨c,rest⟩ := ih
    exact ⟨_,.cons row rest⟩

theorem agree_next {q : Bool} {H G : History} {n : Nat} {op : Operation} {p : Int}
    {xs ys us vs : List Int} (past : SamePast n H G)
    (row : ActualRow q H n op p xs ys) (copy : ActualRow q G n op p us vs) : SamePast (n+1) H G := by
  constructor
  · intro t le z
    by_cases old : t≤n
    · exact past.domain t old z
    · have eq : t=n+1 := by omega
      rw [eq,row.dictionary,copy.dictionary]
      cases op <;> simp [nextDomain,past.domain n (Nat.le_refl _)]
  · intro t lt z
    by_cases old : t<n
    · exact past.marks t old z
    · have eq : t=n := by omega
      rw [eq,row.greedy,copy.greedy]
      exact past.hit q p z

/-- No two executions from the same initial history can choose different
marks on a common input prefix. -/
theorem KeyExecution.deterministic {q : Bool} {H G : History} {n : Nat} {xs ys : List Int}
    {w : List (Operation × Int)} (run : KeyExecution q H n xs w)
    (other : KeyExecution q G n ys w) (past : SamePast n H G) : SamePast (n+w.length) H G := by
  induction run generalizing ys with
  | done => simpa using past
  | cons row _ ih =>
    cases other with
    | cons copy tail =>
      have result := ih tail (agree_next past row copy)
      simpa [Nat.add_assoc,Nat.add_comm 1] using result

/-- Construct a Greedy history and all its actual emitted marks, from
a prescribed geometric past plus a legal word of specific keys. -/
theorem realize (q : Bool) {xs : List Int} {w : List (Operation × Int)} (legal : LegalKeys xs w)
    (H : History) (n : Nat) (dict : Dictionary H n xs) :
    ∃ G, SamePast n H G ∧ KeyExecution q G n xs w := by
  induction legal generalizing n H with
  | nil => exact ⟨H,.refl ..,.done ..⟩
  | @cons xs ys op p rest change _ ih =>
    obtain ⟨J,past,row⟩ := append_row q H n dict change
    obtain ⟨G,following,run⟩ := ih J (n+1) (row.next (past.dictionary dict))
    exact ⟨G,past.trans (following.restrict (by omega)),.cons (actual_transport following row) run⟩

theorem realize_points (q : Bool) {xs : List Int} {w : List (Operation × Int)}
    (legal : LegalKeys xs w) (H : History) (n : Nat) (dict : Dictionary H n xs) :
    ∃ G : History, ∃ points : List (Nat × Int), SamePast n H G ∧ KeyExecution q G n xs w ∧
      points.Nodup ∧ points.length ≤ dequeCoefficient*(xs.length+w.length) ∧
      ∀ j z, (j,z)∈points ↔ n≤j ∧ j<n+w.length ∧ G.mark z j := by
  obtain ⟨G,past,run⟩ := realize q legal H n dict
  obtain ⟨c,trace⟩ := run.as_trace
  obtain ⟨pts,nd,bound,marks⟩ := linear_deque_points trace (past.dictionary dict)
  exact ⟨G,pts,past,run,nd,by simpa using bound,by simpa using marks⟩

end DequeGeometry
