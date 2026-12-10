import Std

/-! Day pieces for the dyadic Greedy calendar. For a fixed far-date piece J,
list the selected cells in later service pieces by time, farthest target
first on an individual row. Their targets cannot form a, b, a with a
nearer than b. This file proves the required OR expansion for precisely
that geometric condition, without assuming a Davenport-Schinzel bound. -/

namespace DequeCalendar

/-- The cells retained after keeping one use of each physical identity per
service piece. The concrete group names are the later pieces I for one
fixed FAR piece J, and target names increase with physical death time. -/
structure Bucket where
  size : Nat
  group : Nat→Nat
  key : Nat→Nat
  groups : List Nat
  names : List Nat
  groupKnown : ∀ i<size, group i ∈ groups
  nameKnown : ∀ i<size, key i ∈ names
  chronological : ∀ i j, i≤j → j<size → group i≤group j
  distinctPair : ∀ i j, i<size → j<size → group i=group j → key i=key j → i=j
  noEnclosing : ∀ i j k, i<j → j<k → k<size → key i=key k → key j≤key i

namespace Bucket

private def first (B : Bucket) (i : Nat) : Prop := i=0 ∨ B.group (i-1)≠B.group i

private instance (B : Bucket) (i : Nat) : Decidable (B.first i) := inferInstanceAs (Decidable (_ ∨ _))

private def charge (B : Bucket) (i : Nat) : Sum Nat (Sum Nat Nat) :=
  if B.first i then .inl (B.group i) else if B.key (i-1)<B.key i then
    .inr (.inl (B.key (i-1))) else .inr (.inr (B.key i))

private def inventory (B : Bucket) : List (Sum Nat (Sum Nat Nat)) :=
  B.groups.map .inl ++ B.names.map (fun x => .inr (.inl x)) ++ B.names.map (fun x => .inr (.inr x))

private theorem in_inventory (B : Bucket) {i : Nat} (hi : i<B.size) : B.charge i∈B.inventory := by
  unfold charge inventory
  split
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (B.groupKnown i hi)))
  · split
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (B.nameKnown (i-1) (by omega))))
    · exact List.mem_append_right _ (List.mem_map_of_mem (B.nameKnown i hi))

private theorem same_group_start (B : Bucket) {i j : Nat} (order : i<j) (h : j<B.size)
    (same : B.group i=B.group j) : ¬B.first j := by
  have prior := B.chronological i (j-1) (by omega) (by omega)
  have now := B.chronological (j-1) j (by omega) h
  unfold first
  omega

private theorem unequal_within (B : Bucket) {i : Nat} (ok : i<B.size) (inner : ¬B.first i) :
    0<i ∧ B.key (i-1) ≠ B.key i := by
  have nz : i≠0 := fun h => inner (Or.inl h)
  have g : B.group (i-1)=B.group i := by
    by_cases eq : B.group (i-1)=B.group i
    · exact eq
    · exact False.elim (inner (Or.inr eq))
  refine ⟨by omega,?_⟩
  intro eq
  have time := B.distinctPair (i-1) i (by omega) ok g eq
  omega

private theorem rise_distinct (B : Bucket) {i j : Nat} (ord : i<j) (hi : 0<i) (endJ : j<B.size)
    (up : B.key (i-1)<B.key i) (equal : B.key (i-1)=B.key (j-1)) : False := by
  by_cases next : i=j-1
  · rw [←next] at equal; omega
  · have later := B.noEnclosing (i-1) i (j-1) (by omega) (by omega) (by omega) equal
    omega

private theorem fall_distinct (B : Bucket) {i j : Nat} (ord : i<j) (endJ : j<B.size)
    (down : B.key j<B.key (j-1)) (equal : B.key i=B.key j) : False := by
  by_cases next : i=j-1
  · rw [←next] at down; omega
  · have enclosed := B.noEnclosing i (j-1) j (by omega) (by omega) endJ equal
    omega

private theorem charge_ne (B : Bucket) {i j : Nat} (ord : i<j) (endJ : j<B.size) : B.charge i≠B.charge j := by
  intro eq
  by_cases ib : B.first i <;> by_cases jb : B.first j
  · have groupEq : B.group i=B.group j := by simpa [charge,ib,jb] using eq
    exact B.same_group_start ord endJ groupEq jb
  · unfold charge at eq; simp only [ib,jb,↓reduceIte] at eq; split at eq <;> contradiction
  · unfold charge at eq; simp only [ib,jb,↓reduceIte] at eq; split at eq <;> contradiction
  · have ii := B.unequal_within (by omega : i<B.size) ib
    have jj := B.unequal_within endJ jb
    by_cases up : B.key (i-1)<B.key i <;> by_cases up' : B.key (j-1)<B.key j
    · have same : B.key (i-1)=B.key (j-1) := by simpa [charge,ib,jb,up,up'] using eq
      exact B.rise_distinct ord ii.1 endJ up same
    · simp [charge,ib,jb,up,up'] at eq
    · simp [charge,ib,jb,up,up'] at eq
    · have same : B.key i=B.key j := by simpa [charge,ib,jb,up,up'] using eq
      have d : B.key j<B.key (j-1) := by rcases jj with ⟨_,ne⟩; omega
      exact B.fall_distinct ord endJ d same

/-- First cells charge their positive macro-group entry. A strict rise inside
a group charges the last occurrence of its lower source. A strict fall
charges the first occurrence of its lower destination. -/
theorem receipt (B : Bucket) : B.size≤B.groups.length+2*B.names.length := by
  have noDup : ((List.range B.size).map B.charge).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intros i j hi hj ne eq
    rcases Nat.lt_trichotomy i j with lt | eq' | gt
    · exact B.charge_ne lt (List.mem_range.mp hj) eq
    · exact ne eq'
    · exact B.charge_ne gt (List.mem_range.mp hi) eq.symm
  have subset : (List.range B.size).map B.charge ⊆ B.inventory := by
    intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx; exact B.in_inventory (List.mem_range.mp hi)
  have bound := noDup.length_le_of_subset subset
  simp only [inventory,List.length_append,List.length_map,List.length_range] at bound
  omega

end Bucket

private theorem collect (bs : List Bucket) :
    (bs.map Bucket.size).sum ≤ (bs.map (fun b => b.groups.length)).sum +
      2*(bs.map (fun b => b.names.length)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have one := b.receipt
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Arithmetic assembly of the two chronological OR contractions, leaving
the local survival and geometric entry statements explicit. k is the
single-bin oscillator threshold, h the number of positive-activity targets,
U their total actual FAR incidence budget, and r the selected near rows. -/
theorem single_bin_bound (bs : List Bucket) (raw repeats diagonal pieces macroMass h U r k C : Nat)
    (account : raw≤repeats+diagonal+(bs.map Bucket.size).sum)
    (two_ends : repeats≤2*r)
    (same_piece : diagonal≤U)
    (date_resources : (bs.map (fun b => b.names.length)).sum≤U)
    (macro_entries : (bs.map (fun b => b.groups.length)).sum≤macroMass)
    (square : macroMass≤C*(k*pieces))
    (pieces_bound : pieces≤3*h)
    (unit_cost : k*h≤3*U) :
    raw≤2*r+(3+9*C)*U := by
  have material := collect bs
  have width := Nat.mul_le_mul_left k pieces_bound
  have triple : k*(3*h)=3*(k*h) := by ac_rfl
  rw [triple] at width
  have budget : k*pieces≤9*U := by omega
  have packed := Nat.mul_le_mul_left C budget
  have c9 : C*(9*U)=9*C*U := by ac_rfl
  rw [c9] at packed
  rw [Nat.add_mul]
  omega

structure Cell where
  row : Nat
  key : Nat
  date : Nat
  deriving DecidableEq, Inhabited, Repr

/-- Chronological order, with the farther physical key first on ties.
The names of co-live keys increase in true death order. -/
def Before (a b : Cell) : Prop := a.row<b.row ∨ (a.row=b.row ∧ b.key<a.key)

structure History where
  marks : List Cell
  rows : List Nat
  far : List (Nat×Nat)
  block : Nat→Nat
  blockCount : Nat
  ordered : marks.Pairwise Before
  row_mem : ∀ e∈marks, e.row∈rows
  far_mem : ∀ e∈marks, (e.key,e.date)∈far
  date_before : ∀ e∈marks, e.date<e.row
  piece_bound : ∀ e∈marks, block e.row<blockCount
  mono : ∀ {a b}, a≤b → block a≤block b
  uniqueKey : ∀ e∈marks, ∀ z∈marks, e.row=z.row → e.key=z.key → e=z
  /-- A repeated target before the piece ends cannot have been co-stamped
  between two selected survivors on that same near row. -/
  flanks : ∀ e∈marks, ∀ z∈marks, e.key=z.key → block e.row=block z.row → e.row<z.row →
    ∀ l∈marks, ∀ r∈marks, l.row=e.row → r.row=e.row → l.key<e.key → ¬e.key<r.key
  /-- A nearer key persists from its first selection through its second.
  Thus any intervening farther selection must have a last far date strictly
  newer than the old near stamp of this living blocker. -/
  barrier : ∀ a∈marks, ∀ b∈marks, ∀ c∈marks, a.row<b.row → b.row≤c.row →
    a.key=c.key → a.key<b.key → a.row<b.date

namespace History

private theorem inject_count (xs : List α) (ys : List β) (f : α→β) (nd : xs.Nodup)
    (inside : ∀a∈xs, f a∈ys) (inj : ∀a∈xs, ∀b∈xs, f a=f b → a=b) : xs.length≤ys.length := by
  have noDup : (xs.map f).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (fun ha hb ne eq => ne (inj _ ha _ hb eq)))
  have sub : xs.map f ⊆ ys := by
    intro a ha; obtain ⟨k,insideK,rfl⟩ := List.mem_map.mp ha; exact inside _ insideK
  simpa using noDup.length_le_of_subset sub

theorem nodup_marks (s : History) : s.marks.Nodup :=
  s.ordered.imp (fun h eq => by subst_vars; unfold Before at h; omega)

def repeats (s : History) (e : Cell) : Bool := s.marks.any (fun z =>
  decide (e.key=z.key ∧ s.block e.row=s.block z.row ∧ e.row<z.row))

def kept (s : History) := s.marks.filter (fun e => !s.repeats e)

private theorem repeat_iff (s : History) (e : Cell) : s.repeats e ↔
    ∃ z∈s.marks, e.key=z.key ∧ s.block e.row=s.block z.row ∧ e.row<z.row := by
  simp [repeats,List.any_eq_true]

private def earlier (s : History) (e : Cell) : Bool := s.marks.any (fun l =>
  decide (l.row=e.row ∧ l.key<e.key))

private theorem earlier_iff (s : History) (e : Cell) : s.earlier e ↔
    ∃ l∈s.marks, l.row=e.row ∧ l.key<e.key := by
  simp [earlier,List.any_eq_true]

private theorem no_larger (s : History) {e : Cell} (mem : e∈s.marks) (rep : s.repeats e)
    (left : s.earlier e) {r : Cell} (hr : r∈s.marks) (row : r.row=e.row) : r.key≤e.key := by
  obtain ⟨z,hz,k,b,t⟩ := (s.repeat_iff e).1 rep
  obtain ⟨l,hl,rr,lt⟩ := (s.earlier_iff e).1 left
  exact Nat.le_of_not_gt (s.flanks e mem z hz k b t l hl r hr rr row lt)

private def side (s : History) (e : Cell) : Sum Nat Nat := if s.earlier e then .inr e.row else .inl e.row

/-- Lost row multiplicities occupy at most the two ends of every selected
true row, even when an arbitrary subset of rows is retained in the bin. -/
theorem repeated_ends (s : History) : (s.marks.filter s.repeats).length≤2*s.rows.length := by
  let labels : List (Sum Nat Nat) := s.rows.map .inl ++ s.rows.map .inr
  have bound : (s.marks.filter s.repeats).length≤labels.length := by
    apply inject_count _ _ s.side (s.nodup_marks.filter _)
    · intro e h
      have mem := s.row_mem _ (List.mem_filter.mp h).1
      unfold side; split
      · exact List.mem_append_right _ (List.mem_map_of_mem mem)
      · exact List.mem_append_left _ (List.mem_map_of_mem mem)
    · intro e he z hz same
      obtain ⟨mem,rep⟩ := List.mem_filter.mp he
      obtain ⟨mZ,rZ⟩ := List.mem_filter.mp hz
      cases a : s.earlier e <;> cases b : s.earlier z <;> simp [side,a,b] at same
      · have notE := (s.earlier_iff e).2
        have notZ := (s.earlier_iff z).2
        have x : ¬z.key<e.key := fun lt => by have h := notE ⟨z,mZ,same.symm,lt⟩; simp [a] at h
        have y : ¬e.key<z.key := fun lt => by have h := notZ ⟨e,mem,same,lt⟩; simp [b] at h
        exact s.uniqueKey e mem z mZ same (by omega)
      · have x := s.no_larger mem rep a mZ same.symm
        have y := s.no_larger mZ rZ b mem same
        exact s.uniqueKey e mem z mZ same (by omega)
  simpa [labels,Nat.two_mul] using bound

/-- Each remaining (service piece, physical key) appears only once. -/
theorem retained_unique (s : History) {e z : Cell} (he : e∈s.kept) (hz : z∈s.kept)
    (key : e.key=z.key) (piece : s.block e.row=s.block z.row) : e=z := by
  obtain ⟨em,ee⟩ := List.mem_filter.mp he
  obtain ⟨zm,zz⟩ := List.mem_filter.mp hz
  rcases Nat.lt_trichotomy e.row z.row with lt|eq|gt
  · have re := (s.repeat_iff e).2 ⟨z,zm,key,piece,lt⟩; simp [re] at ee
  · exact s.uniqueKey e em z zm eq key
  · have rz := (s.repeat_iff z).2 ⟨e,em,key.symm,piece.symm,gt⟩; simp [rz] at zz

def diagonal (s : History) := s.kept.filter (fun e => decide (s.block e.row=s.block e.date))

theorem diagonal_bound (s : History) : s.diagonal.length≤s.far.length := by
  apply inject_count _ _ (fun e => (e.key,e.date)) ((s.nodup_marks.filter _).filter _)
  · intro e h; exact s.far_mem _ (List.mem_filter.mp (List.mem_filter.mp h).1).1
  · intro e he z hz eq
    obtain ⟨ke,diagE⟩ := List.mem_filter.mp he
    obtain ⟨kz,diagZ⟩ := List.mem_filter.mp hz
    obtain ⟨k,d⟩ := Prod.mk.inj eq
    apply s.retained_unique ke kz k
    exact (of_decide_eq_true diagE).trans ((congrArg s.block d).trans (of_decide_eq_true diagZ).symm)

def route (s : History) (e : Cell) : Option Nat :=
  if s.block e.date<s.block e.row then some (s.block e.date) else none

def later (s : History) (j : Nat) := s.kept.filter (fun e => decide (s.route e=some j))

def groups (s : History) (j : Nat) := (List.range s.blockCount).filter (fun i =>
  (s.later j).any (fun e => decide (s.block e.row=i)))

def names (s : History) (j : Nat) := (s.far.filter (fun p => decide (s.block p.2=j))).map Prod.fst

private def atCell (xs : List Cell) (i : Nat) := if h : i<xs.length then xs[i] else default

private theorem route_iff (s : History) (e : Cell) (j : Nat) :
    s.route e=some j ↔ s.block e.date=j ∧ j<s.block e.row := by
  unfold route
  by_cases lt : s.block e.date<s.block e.row
  · simp [lt]; intro eq; omega
  · simp [lt]; omega

private theorem later_facts (s : History) {j : Nat} {e : Cell} (h : e∈s.later j) :
    e∈s.kept ∧ e∈s.marks ∧ s.block e.date=j ∧ j<s.block e.row := by
  obtain ⟨ke,d⟩ := List.mem_filter.mp h
  exact ⟨ke,(List.mem_filter.mp ke).1,(s.route_iff e j).1 (of_decide_eq_true d)⟩

private theorem later_mem (s : History) {i j : Nat} (hi : i<(s.later j).length) :
    atCell (s.later j) i∈s.later j := by simp [atCell,hi,List.getElem_mem]

private theorem later_order (s : History) {i k j : Nat} (ik : i<k) (last : k<(s.later j).length) :
    Before (atCell (s.later j) i) (atCell (s.later j) k) := by
  have sorted : (s.later j).Pairwise Before := (s.ordered.filter _).filter _
  have ii : i<(s.later j).length := by omega
  simpa only [atCell,ii,last,↓reduceDIte] using List.pairwise_iff_getElem.mp sorted i k ii last ik

/-- The rank sequence is an actual subsequence of the kept cells. Its order-two
exclusion follows solely from `barrier`, literal chronology and farthest-first
tie breaking. -/
def bucket (s : History) (j : Nat) : Bucket where
  size := (s.later j).length
  group := fun i => s.block (atCell (s.later j) i).row
  key := fun i => (atCell (s.later j) i).key
  groups := s.groups j
  names := s.names j
  groupKnown := by
    intro i hi
    have mem := s.later_mem hi
    have props := s.later_facts mem
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (s.piece_bound _ props.2.1), List.any_eq_true.mpr ⟨_,mem,by simp⟩⟩
  nameKnown := by
    intro i hi
    have mem := s.later_mem hi
    have props := s.later_facts mem
    apply List.mem_map.mpr
    refine ⟨((atCell (s.later j) i).key,(atCell (s.later j) i).date),?_,rfl⟩
    exact List.mem_filter.mpr ⟨s.far_mem _ props.2.1,by simp [props.2.2.1]⟩
  chronological := by
    intro i k ik hk
    rcases Nat.lt_or_eq_of_le ik with lt|eq
    · have ord := s.later_order lt hk
      apply s.mono; unfold Before at ord; omega
    · subst k; exact Nat.le_refl _
  distinctPair := by
    intro a b ha hb gr ky
    have eq := s.retained_unique (s.later_facts (s.later_mem ha)).1
      (s.later_facts (s.later_mem hb)).1 ky gr
    rcases Nat.lt_trichotomy a b with lt|same|gt
    · have h := s.later_order lt hb; rw [eq] at h; unfold Before at h; omega
    · exact same
    · have h := s.later_order gt ha; rw [eq] at h; unfold Before at h; omega
  noEnclosing := by
    intro a b c ab bc hc same
    have ha : a<(s.later j).length := by omega
    have hb : b<(s.later j).length := by omega
    have aIn := s.later_facts (s.later_mem ha)
    have bIn := s.later_facts (s.later_mem hb)
    have cIn := s.later_facts (s.later_mem hc)
    have one := s.later_order ab hb
    have two := s.later_order bc hc
    apply Nat.le_of_not_gt
    intro hot
    have inTime := s.barrier _ aIn.2.1 _ bIn.2.1 _ cIn.2.1
      (by unfold Before at one; omega) (by unfold Before at two; omega) same hot
    have cutoff := s.mono (Nat.le_of_lt inTime)
    omega

private def tally (levels : List Nat) (f : Nat→Nat) := (levels.map f).sum

private theorem tally_add (js : List Nat) (f g : Nat→Nat) :
    tally js (fun j => f j+g j)=tally js f+tally js g := by
  induction js <;> simp_all [tally] <;> omega

private theorem singleton_tally (js : List Nat) (nd : js.Nodup) (v : Nat) :
    tally js (fun j => if v=j then 1 else 0) = if v∈js then 1 else 0 := by
  induction js with
  | nil => simp [tally]
  | cons x xs ih =>
    obtain ⟨outside,rest⟩ := List.nodup_cons.mp nd
    change (if v=x then 1 else 0) + tally xs (fun j => if v=j then 1 else 0) = _
    rw [ih rest]
    by_cases same : v=x
    · subst x; simp [outside]
    · simp [same]

private theorem histogram (xs : List α) (js : List Nat) (nd : js.Nodup) (f : α→Option Nat) :
    tally js (fun j => (xs.filter (fun x => decide (f x=some j))).length) =
      (xs.filter (fun x => (f x).any (fun i => decide (i∈js)))).length := by
  induction xs with
  | nil => induction js with | nil => rfl | cons x xs ih => simp [tally] at *; exact ih nd.2
  | cons x xs ih =>
    cases fx : f x with
    | none => simpa [List.filter,fx] using ih
    | some b =>
      have forms : (fun j => ((x::xs).filter (fun k => decide (f k=some j))).length) = fun j =>
          (if b=j then 1 else 0) + (xs.filter (fun k => decide (f k=some j))).length := by
        funext j; by_cases e : b=j <;> simp [List.filter,fx,e,Nat.add_comm]
      rw [forms,tally_add,singleton_tally js nd b,ih]
      by_cases mem : b∈js <;> simp [List.filter,fx,mem,Nat.add_comm]

/-- All integer heights of the calendar's OR matrix are binary: a pair (I,J)
is charged once when some kept cell in service group I uses FAR block J. -/
def macroMass (s : History) := tally (List.range s.blockCount) (fun j => (s.groups j).length)

private theorem later_total (s : History) :
    s.kept.length = s.diagonal.length+tally (List.range s.blockCount) (fun j => (s.later j).length) := by
  have hist := histogram s.kept (List.range s.blockCount) List.nodup_range s.route
  change tally (List.range s.blockCount) (fun j => (s.later j).length)=_ at hist
  rw [hist]
  let same := fun e : Cell => decide (s.block e.row=s.block e.date)
  have partition := (List.filter_append_perm same s.kept).length_eq
  simp only [List.length_append] at partition
  have matchPred {e : Cell} (he : e∈s.kept) :
      (!same e) = (s.route e).any (fun i => decide (i∈List.range s.blockCount)) := by
    have orig := (List.mem_filter.mp he).1
    have d := s.mono (Nat.le_of_lt (s.date_before _ orig))
    have r := s.piece_bound _ orig
    by_cases eq : s.block e.row=s.block e.date
    · simp [same,route,eq]
    · have strict : s.block e.date<s.block e.row := by omega
      have inside : s.block e.date<s.blockCount := by omega
      simp [same,route,eq,strict,inside]
  have equivalent := List.filter_congr (l:=s.kept) (fun e he => matchPred he)
  change (s.kept.filter same).length+(s.kept.filter (fun e => !same e)).length=s.kept.length at partition
  rw [equivalent] at partition
  exact partition.symm

private theorem names_total (s : History) :
    tally (List.range s.blockCount) (fun j => (s.names j).length) ≤ s.far.length := by
  have h := histogram s.far (List.range s.blockCount) List.nodup_range (fun p => some (s.block p.2))
  have sizes : tally (List.range s.blockCount) (fun j => (s.names j).length) =
      tally (List.range s.blockCount) (fun j => (s.far.filter (fun p => decide (some (s.block p.2)=some j))).length) := by
    simp [names,tally]
  rw [sizes,h]
  exact List.length_filter_le _ _

/-- Final individual-bin theorem on genuine ordered calendar cells. The
remaining external inputs are the number of chronological pieces, the
ordinary oscillator square estimate on their actual occupied OR cells, and
the single-bin inequality relating k times the population to FAR activity. -/
theorem literal_single_bin_bound (s : History) (h k C : Nat)
    (square : s.macroMass≤C*(k*s.blockCount))
    (pieces : s.blockCount≤3*h) (active : k*h≤3*s.far.length) :
    s.marks.length≤2*s.rows.length+(3+9*C)*s.far.length := by
  let bs := (List.range s.blockCount).map s.bucket
  have amount : (bs.map Bucket.size).sum=tally (List.range s.blockCount) (fun j => (s.later j).length) := by
    simp [bs,bucket,tally,List.map_map,Function.comp_def]
  have gp : (bs.map (fun b => b.groups.length)).sum=s.macroMass := by simp [bs,macroMass,bucket,tally,List.map_map,Function.comp_def]
  have nm : (bs.map (fun b => b.names.length)).sum=tally (List.range s.blockCount) (fun j => (s.names j).length) := by
    simp [bs,bucket,tally,List.map_map,Function.comp_def]
  have partition := (List.filter_append_perm s.repeats s.marks).length_eq
  change (s.marks.filter s.repeats ++ s.kept).length=s.marks.length at partition
  rw [List.length_append] at partition
  have kept := s.later_total
  apply single_bin_bound bs s.marks.length (s.marks.filter s.repeats).length s.diagonal.length s.blockCount
    s.macroMass h s.far.length s.rows.length k C _ s.repeated_ends s.diagonal_bound _ _ square pieces active
  · omega
  · rw [nm]; exact s.names_total
  · rw [gp]; exact Nat.le_refl _

end History

end DequeCalendar
