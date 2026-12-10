import Geometry.Oscillator
import Audits.MatrixBootstrap
import Audits.CalendarContraction

/-! The occupied matrix of retained true contacts on chronological death
pieces, and its actual relaxed oscillator exclusion. A coarse pattern lifts
one cell at a time; strict comparisons lift, and no ordering is asserted
inside either of the two free side groups. -/

namespace DequeOscMatrix
open DequeMatrix

structure Mark (m : Matrix) (r c : Nat) where
  row : Nat
  col : Nat
  rowBound : row<r
  colBound : col<c
  hit : m row col

structure Pattern {α : Type} (row col : α→Nat) where
  guard : α
  center : α
  afterCenter : α
  pairs : List (α×α)
  first : row guard<row center
  centerRows : row center<row afterCenter
  capColumns : col center<col afterCenter ∧ col afterCenter<col guard
  sideRows : ∀a∈pairs, row guard<row a.1 ∧ row a.1<row center ∧ row afterCenter<row a.2
  sideColumns : ∀a∈pairs, col a.1<col a.2 ∧ col a.2<col center
  separated : pairs.Pairwise (fun a b => col a.2<col b.1)

namespace Pattern

def transport {α β : Type} {r c : α→Nat} {r' c' : β→Nat} (G : Pattern r c)
    (f : α→β) (row : ∀a b, r a<r b → r' (f a)<r' (f b))
    (col : ∀a b, c a<c b → c' (f a)<c' (f b)) : Pattern r' c' where
  guard := f G.guard
  center := f G.center
  afterCenter := f G.afterCenter
  pairs := G.pairs.map (fun s => (f s.1,f s.2))
  first := row _ _ G.first
  centerRows := row _ _ G.centerRows
  capColumns := ⟨col _ _ G.capColumns.1,col _ _ G.capColumns.2⟩
  sideRows := by
    intro s hs; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨a,b,c⟩ := G.sideRows t ht
    exact ⟨row _ _ a,row _ _ b,row _ _ c⟩
  sideColumns := by
    intro s hs; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨a,b⟩ := G.sideColumns t ht; exact ⟨col _ _ a,col _ _ b⟩
  separated := List.pairwise_map.mpr (G.separated.imp (fun h => col _ _ h))

def physical {cal : DequeOscillator.Calendar}
    (G : Pattern (fun e : DequeOscillator.Entry cal => e.row) (fun e => e.date)) :
    DequeOscillator.FiveGroups cal :=
  ⟨G.guard,G.center,G.afterCenter,G.pairs,G.centerRows,G.capColumns,G.sideRows,G.sideColumns,G.separated⟩

end Pattern

def Avoids (k : Nat) (m : Matrix) (r c : Nat) : Prop :=
  ∀ G : Pattern (fun z : Mark m r c => z.row) (fun z => z.col), G.pairs.length≠k

theorem reflects {raw compact : Matrix} {r c r' c' k : Nat} (avoid : Avoids k raw r c)
    (f : Mark compact r' c'→ Mark raw r c)
    (row : ∀a b, a.row<b.row → (f a).row<(f b).row)
    (col : ∀a b, a.col<b.col → (f a).col<(f b).col) : Avoids k compact r' c' := by
  intro G hit
  let take := G.transport f row col
  apply avoid take
  simpa [take,Pattern.transport] using hit

end DequeOscMatrix

namespace DequeCalendar.History
open DequeMatrix DequeOscMatrix

def coarseMatrix (s : History) : Matrix := fun i j =>
  (s.later j).any (fun e => decide (s.block e.row=i))

private theorem rangeMass (n : Nat) (f : Nat→Nat) : ((List.range n).map f).sum=DequeMatrix.sum n f := by
  induction n <;> simp_all [DequeMatrix.sum,List.range_succ,List.map_append,List.sum_append]

private theorem countMarked (xs : List Nat) (p : Nat→Bool) :
    (xs.filter p).length=(xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases q : p x <;> simp [q,ih] <;> omega

theorem macro_mass (s : History) : s.macroMass=mass s.coarseMatrix s.blockCount s.blockCount := by
  rw [transpose_mass]
  unfold macroMass
  change ((List.range s.blockCount).map (fun j => (s.groups j).length)).sum=_
  rw [rangeMass]
  suffices eq : (fun j => (s.groups j).length) = (fun j => rowSum (transpose s.coarseMatrix) j s.blockCount) from congrArg (DequeMatrix.sum s.blockCount) eq
  funext j
  unfold groups rowSum transpose coarseMatrix
  rw [countMarked,rangeMass]

/-- Local bridge from a calendar mark to its actual non-source near occurrence,
including the physical death-ordered name and the activity test. -/
structure Realization (s : History) (cal : DequeOscillator.Calendar) (K : Nat) : Prop where
  entry : ∀e∈s.marks, ∃ v : DequeOscillator.Entry cal, v.row=e.row ∧ v.date=e.date ∧
    cal.death v.key=e.key ∧ (DequeOscillator.activity cal v).length≤K

private theorem recover (s : History) (cal : DequeOscillator.Calendar) (K : Nat)
    (phys : s.Realization cal K) (z : Mark s.coarseMatrix s.blockCount s.blockCount) :
    ∃ v : DequeOscillator.Entry cal, s.block v.row=z.row ∧ s.block v.date=z.col ∧
      (DequeOscillator.activity cal v).length≤K := by
  obtain ⟨e,he,raw⟩ := List.any_eq_true.mp z.hit
  have er : s.block e.row=z.row := of_decide_eq_true raw
  obtain ⟨keep,good⟩ := List.mem_filter.mp he
  have old : e∈s.marks := (List.mem_filter.mp keep).1
  have eR : s.route e=some z.col := of_decide_eq_true good
  unfold route at eR
  split at eR
  · next lt =>
    obtain ⟨v,row,date,_,cap⟩ := phys.entry e old
    exact ⟨v,row ▸ er,date ▸ Option.some.inj eR,cap⟩
  · contradiction

/-- The physical five-group exclusion applies to the literal OR matrix,
even if a side group's coordinate is repeated at many different raw dates. -/
theorem macro_avoids (s : History) (cal : DequeOscillator.Calendar) (K : Nat) (phys : s.Realization cal K) :
    Avoids (K+1) s.coarseMatrix s.blockCount s.blockCount := by
  classical
  let f := fun z => Classical.choose (recover s cal K phys z)
  have spec := fun z => Classical.choose_spec (recover s cal K phys z)
  have rows (a b : Mark s.coarseMatrix s.blockCount s.blockCount) (ord : a.row<b.row) : (f a).row<(f b).row := by
    apply Nat.lt_of_not_ge
    intro reverse
    have reflected := s.mono reverse
    have aa := (spec a).1; have bb := (spec b).1
    change s.block (f a).row=a.row at aa
    change s.block (f b).row=b.row at bb
    omega
  have cols (a b : Mark s.coarseMatrix s.blockCount s.blockCount) (ord : a.col<b.col) : (f a).date<(f b).date := by
    apply Nat.lt_of_not_ge
    intro reverse
    have reflected := s.mono reverse
    have aa := (spec a).2.1; have bb := (spec b).2.1
    change s.block (f a).date=a.col at aa
    change s.block (f b).date=b.col at bb
    omega
  intro g len
  let genuine := g.transport f rows cols
  exact DequeOscillator.relaxed_exclusion genuine.physical K
    (by simpa [genuine,Pattern.physical,Pattern.transport] using len) (spec g.center).2.2

/-- Explicit remaining finite matrix input. The calendar's zero-one OR
pattern is derived from the real activity witnesses. No estimate on the
expanded entries is presupposed. -/
theorem single_bin_from_oscillator (s : History) (cal : DequeOscillator.Calendar) (K C h : Nat)
    (phys : s.Realization cal K)
    (square : ∀ n m, Avoids (K+1) m n n → mass m n n≤C*((K+1)*n))
    (pieces : s.blockCount≤3*h) (active : (K+1)*h≤3*s.far.length) :
    s.marks.length≤2*s.rows.length+(3+9*C)*s.far.length := by
  apply s.literal_single_bin_bound h (K+1) C _ pieces active
  rw [s.macro_mass]; exact square _ _ (s.macro_avoids cal K phys)

end DequeCalendar.History
