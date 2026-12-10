import Splay.PhysicalOscillator

/-! A selected donor contributes one row and a chronological interval of
individual promotion dates contributes one column. The lag hypothesis may
count only acquisitions strictly *after the end* of this interval. -/
namespace DequeSplay
open DequeMatrix DequeOscMatrix DequeHorizontal

/-- Index of a time slab and its upper boundary. Separating operation dates
can be assigned to either neighbor. Only the order of different slabs matters. -/
structure TimeSlabs where
  index : Nat → Nat
  upper : Nat → Nat
  contains : ∀ t, t ≤ upper (index t)
  separates : ∀ {a b}, index a < index b → upper (index a) ≤ b

namespace TimeSlabs

theorem time_lt (J : TimeSlabs) {a b} (lt : J.index a < J.index b) : a < b := by
  have le := Nat.le_trans (J.contains a) (J.separates lt)
  exact Nat.lt_of_le_of_ne le (fun e => by subst b; omega)

end TimeSlabs
namespace Trace

structure SlabReceipts (H : Trace) (J : TimeSlabs) (k K : Nat) where
  entries : Nat → List H.Receipt
  owner : ∀ r e, e ∈ entries r → e.donor = r
  order : ∀ r, (entries r).Pairwise (fun a b => a.acquire < b.acquire)
  lag : ∀ r e, e ∈ entries r →
    ((entries r).filter (fun a => decide
      (J.upper (J.index e.date) < a.acquire ∧ a.acquire < e.acquire))).length < k
  activity : ∀ r e, e ∈ entries r → (H.farTimes e.target).length ≤ K

namespace SlabReceipts
variable {H : Trace} {J : TimeSlabs} {k K : Nat}

def matrix (L : H.SlabReceipts J k K) (R : Nat → Nat) : Matrix :=
  fun i j => (L.entries (R i)).any (fun e => J.index e.date == j)

theorem hit {L : H.SlabReceipts J k K} {R : Nat → Nat} {i j}
    (h : L.matrix R i j = true) :
    ∃ e, e ∈ L.entries (R i) ∧ e.donor = R i ∧ J.index e.date = j := by
  obtain ⟨e, m, eq⟩ := List.any_eq_true.mp h
  exact ⟨e, m, L.owner _ _ m, by simpa using eq⟩

def across (L : H.SlabReceipts J k K) (r s : Nat) :=
  (L.entries r).filter (fun e => decide (J.upper (J.index e.date) < s ∧ s < e.acquire))

theorem across_le (L : H.SlabReceipts J k K) (r s : Nat) : (L.across r s).length ≤ k := by
  apply straddle_bound _ Receipt.acquire (fun e => J.upper (J.index e.date)) s k
  · exact (L.order r).sublist (List.filter_sublist ..)
  · intro a m
    simpa using (List.mem_filter.mp m).2
  · intro a m
    have bound := L.lag r a (List.mem_filter.mp m).1
    have sub := (List.filter_sublist
      (p := fun e => decide (J.upper (J.index e.date) < s ∧ s < e.acquire))
      (l := L.entries r)).filter
      (fun b => decide (J.upper (J.index a.date) < b.acquire ∧ b.acquire < a.acquire))
    exact Nat.lt_of_le_of_lt sub.length_le bound

/-- A root-tag in a later slab precedes the upper-right guard. This puts
the *upper boundary*, as well as the tag, before the tested donor's death. -/
theorem dead_of_columns (L : H.SlabReceipts J k K) {R : Nat → Nat} (x : H.Receipt)
    {laterRow guardDate : Nat} (later : x.donor < R laterRow) (early : guardDate < x.donor)
    (js : List Nat) (distinct : js.Nodup)
    (middle : ∀ j ∈ js, J.index x.date < j ∧ j < J.index guardDate ∧
      L.matrix R laterRow j = true) (many : k < js.length) : x.target ≤ R laterRow := by
  apply Nat.le_of_not_gt
  intro survives
  have included : js ⊆ (L.across (R laterRow) x.donor).map (fun y => J.index y.date) := by
    intro j member
    obtain ⟨lt, gt, mark⟩ := middle j member
    obtain ⟨y, row, donor, slab⟩ := hit mark
    have left : x.date < y.date := J.time_lt (by omega)
    have right : J.upper (J.index y.date) ≤ guardDate := J.separates (by omega)
    have dateUpper := J.contains y.date
    have after := receipt_straddles x y (by omega) left (by omega) (by omega)
    exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨row, by simp; omega⟩, slab⟩
  have byNames := distinct.length_le_of_subset included
  simp only [List.length_map] at byNames
  have rowBound := L.across_le (R laterRow) x.donor
  omega

theorem avoids (L : H.SlabReceipts J k K) {r c : Nat} (R : Nat → Nat)
    (rows : ∀ a b, a < b → b < r → R a < R b) :
    AvoidMany (K+2) (k+1) (L.matrix R) r c := by
  classical
  intro G js sorted inside
  apply Nat.lt_of_not_ge
  intro many
  let read := fun (h : Mark (L.matrix R) r c) => Classical.choose (hit h.hit)
  have info (h : Mark (L.matrix R) r c) :
      read h ∈ L.entries (R h.row) ∧ (read h).donor = R h.row ∧ J.index (read h).date = h.col :=
    Classical.choose_spec (hit h.hit)
  let guard := read G.guard
  let x := read G.center
  have guardTime := guard.tagOnCapture.1
  have guardBefore := guard.before
  have gx := (info G.guard).2.1
  have xx := (info G.center).2.1
  have gFirst := rows _ _ G.early G.center.rowBound
  have mid := rows _ _ G.middle G.laterBound
  have early : guard.date < x.donor := by change (read G.guard).date < (read G.center).donor; dsimp [guard] at guardTime guardBefore; omega
  have dead : x.target ≤ R G.later := L.dead_of_columns x (by dsimp [x]; omega) early
    js (sorted.imp Nat.ne_of_lt) (fun j mem => by
      obtain ⟨a,b,h⟩ := inside j mem
      simpa only [x, guard, (info G.center).2.2, (info G.guard).2.2] using And.intro a (And.intro b h))
    (by omega)
  let a := fun i => read (G.p i)
  let b := fun i => read (G.q i)
  have beforeGuard : x.date < guard.date := J.time_lt (by
    obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil (l:=js) (by rintro rfl; simp at many)
    obtain ⟨lo,hi,_⟩ := inside j m
    simpa only [x,guard,(info G.center).2.2,(info G.guard).2.2] using Nat.lt_trans lo hi)
  have old : ∀ i, x.date < (a i).donor ∧ x.date < (b i).donor := by
    intro i
    have ha := (info (G.p i)).2.1
    have hb := (info (G.q i)).2.1
    have left := rows _ _ (G.leftRows i).1 (G.p i).rowBound
    have right := rows _ _ (G.rightRows i) (G.q i).rowBound
    dsimp [a,b,guard] at *
    omega
  have intervals : ∀ i, (a i).date < (b i).date ∧ (b i).date < x.date := by
    intro i
    constructor
    · apply J.time_lt; simpa only [a,b,(info (G.p i)).2.2,(info (G.q i)).2.2] using (G.arms i).1
    · apply J.time_lt; simpa only [b,x,(info (G.q i)).2.2,(info G.center).2.2] using (G.arms i).2
  have lower : ∀ i, (a i).target < x.target := by
    intro i
    have xa := old i
    have fs := intervals i
    have stop := x.target_after
    have upperRow := rows _ _ (G.leftRows i).2 G.center.rowBound
    have donor := (info (G.p i)).2.1
    have val := (a i).valid
    apply H.below_later_tag (by omega : (a i).donor+1 ≤ H.n) (a i).tagOnRelease
      (by omega) (by omega) x.tagOnCapture.2.1 _ (a i).released
    dsimp only [a,x] at *
    omega
  have upper : ∀ i, x.target < (b i).target := by
    intro i
    have beyond := rows _ _ (G.rightRows i) (G.q i).rowBound
    have last := (b i).target_after
    have eq := (info (G.q i)).2.1
    dsimp only [b] at *
    omega
  have apart : ∀ i j, i < j → (b i).date < (a j).date := by
    intro i j less
    apply J.time_lt
    simpa only [a,b,(info (G.q i)).2.2,(info (G.p j)).2.2] using G.order i j less
  have expensive := flanking_activity x a b lower upper intervals apart old
  have cap := L.activity _ x (info G.center).1
  omega

theorem rectangle (L : H.SlabReceipts J k K) (r c : Nat) (R : Nat → Nat)
    (rows : ∀ a b, a < b → b < r → R a < R b) :
    mass (L.matrix R) r c ≤ (k+1)*((5*chunkCoefficient)*((K+2)*max r c)+r) :=
  horizontal_rectangle (by omega) (by omega) (L.avoids R rows)

end SlabReceipts
end Trace
end DequeSplay
