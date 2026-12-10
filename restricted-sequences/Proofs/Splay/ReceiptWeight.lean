import Splay.ReceiptMultiplicity

/-! Cardinal form of the target-sensitive receipt estimate. All first-name
charges below use genuine individual promotions of the indicated targets. -/
namespace DequeSplay
open DequeMatrix DequeHorizontal
namespace Trace
namespace ReceiptRows

variable {H : Trace} {k K : Nat}

private theorem filter_shorter (xs : List α) {p q : α → Bool}
    (incl : ∀ a ∈ xs, p a → q a) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have next := ih (fun x hx => incl x (by simp [hx]))
    have head := incl a (by simp)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- True short lag implies short lag after rounding the lower date up to
the end of its slab. Both calendars keep exactly the same actual marks. -/
def toSlabs (L : H.ReceiptRows k K) (J : TimeSlabs) : H.SlabReceipts J k K where
  entries := L.entries
  owner := L.owner
  order := L.order
  lag r e m := Nat.lt_of_le_of_lt
    (filter_shorter (L.entries r) (by
      intro a _ yes
      have := J.contains e.date
      simp only [decide_eq_true_eq] at *
      omega)) (L.lag r e m)
  activity := L.activity

private theorem sum_add' (n : Nat) (f g : Nat → Nat) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

private theorem sum_mul' (n a : Nat) (f : Nat → Nat) :
    sum n (fun i => a*f i) = a * sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum, ih, Nat.mul_add]

private theorem point_sum (n v : Nat) (bound : v < n) :
    sum n (fun j => if v = j then 1 else 0) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : v = n
    · subst v
      have no : sum n (fun j=>if n=j then 1 else 0) = sum n (fun _=>0) :=
        sum_eq_on (fun j hj => by simp [Nat.ne_of_gt hj])
      simp [sum, no, constant_sum]
    · have lt : v<n := by omega
      simp [sum, e, ih lt]

private theorem bins (xs : List α) (f : α → Nat) (c : Nat) (bounded : ∀ e ∈ xs, f e < c) :
    xs.length = sum c (fun j => (xs.filter (fun e=>f e == j)).length) := by
  induction xs with
  | nil => simp [constant_sum]
  | cons e xs ih =>
    have small := bounded e (by simp)
    have eq := ih (fun x m=>bounded x (by simp [m]))
    have step := sum_eq_on (n:=c) (f:=fun j=>((e::xs).filter (fun e=>f e==j)).length)
      (g:=fun j=>(if f e=j then 1 else 0)+(xs.filter (fun e=>f e==j)).length) (by
        intro j hj; by_cases h : f e=j <;> simp [h,Nat.add_comm])
    rw [step, sum_add', point_sum c (f e) small, ←eq]
    simp [Nat.add_comm]

theorem far_same {a b : H.Receipt} (eq : a.date=b.date) : a.target=b.target := by
  have x := a.far
  have y := b.far
  rw [eq] at x
  cases q : H.op b.date <;> simp [q,Op.Far] at x y <;> omega

noncomputable def newMarks (L : H.ReceiptRows k K) (J : TimeSlabs) (R : Nat → Nat)
    (r i : Nat) := (L.entries (R i)).filter (fun e=>!(L.repeated J R r e))

theorem first_charge (L : H.ReceiptRows k K) (J : TimeSlabs) (R : Nat → Nat) (r : Nat)
    (D : List Nat) (selected : ∀ i < r, ∀ e ∈ L.entries (R i), e.target ∈ D)
    (rows : ∀ i j, i < j → j < r → R i < R j)
    (unique : ∀ i < r, ((L.entries (R i)).map Receipt.target).Nodup) :
    sum r (fun i => (L.newMarks J R r i).length) ≤
      (D.map (fun x => (H.farTimes x).length)).sum := by
  classical
  let dates := fun i => (L.newMarks J R r i).map Receipt.date
  let all := (List.range r).flatMap dates
  have within (i : Nat) (hi : i<r) : (dates i).Nodup := by
    have names := (List.pairwise_map.mp (unique i hi)).filter (fun e=>!(L.repeated J R r e))
    exact List.pairwise_map.mpr (names.imp (fun neq eq => neq (far_same eq)))
  have distinct : all.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i hi; exact within i (List.mem_range.mp hi)
    · apply List.pairwise_lt_range.imp_of_mem
      intro i j hi hj lt a ma b mb eq
      obtain ⟨x,mx,xa⟩ := List.mem_map.mp ma
      obtain ⟨y,my,yb⟩ := List.mem_map.mp mb
      obtain ⟨xm,_⟩ := List.mem_filter.mp mx
      obtain ⟨ym,newY⟩ := List.mem_filter.mp my
      have donor := L.owner _ _ ym
      have sameDate : x.date=y.date := by omega
      have repeated : L.repeated J R r y := repeated_iff.mpr
        ⟨i,List.mem_range.mp hi,by have := rows _ _ lt (List.mem_range.mp hj); omega,
          x,xm,far_same sameDate,congrArg J.index sameDate⟩
      simp [repeated] at newY
  have contained : all ⊆ D.flatMap H.farTimes := by
    intro t m
    obtain ⟨i,hi,mt⟩ := List.mem_flatMap.mp m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mt
    have member := (List.mem_filter.mp mx).1
    have valid := x.valid
    have before := x.before
    have date := x.tagOnCapture.1
    exact List.mem_flatMap.mpr ⟨x.target,selected i (List.mem_range.mp hi) _ member,
      mem_farTimes.mpr ⟨by omega, x.far⟩⟩
  have cost := distinct.length_le_of_subset contained
  simpa [all,dates,List.length_flatMap,range_sum] using cost

private theorem partition_len (xs : List α) (f : α → Bool) :
    xs.length=(xs.filter (fun e=>!(f e))).length+(xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : f a <;> simp [e] <;> omega

/-- Absolute population-free rectangle. The only additive first-occurrence
fee is the number of actual promotions of the specified targets D. -/
theorem target_weight (L : H.ReceiptRows k K) (J : TimeSlabs) (R : Nat → Nat) (r c : Nat)
    (D : List Nat) (selected : ∀ i < r, ∀ e ∈ L.entries (R i), e.target ∈ D)
    (rows : ∀ i j, i < j → j < r → R i < R j)
    (cuts : CutsRows J R r) (bounded : ∀ i < r, ∀ e ∈ L.entries (R i), J.index e.date<c)
    (unique : ∀ i < r, ((L.entries (R i)).map Receipt.target).Nodup) :
    sum r (fun i => (L.entries (R i)).length) ≤
      (D.map (fun x => (H.farTimes x).length)).sum +
      (k+1)*((k+1)*((5*chunkCoefficient)*((K+2)*max r c)+r)) := by
  classical
  let B := L.toSlabs J
  let seen := L.repeated J R r
  let old := fun i => (L.entries (R i)).filter seen
  have cell (i j : Nat) (hi : i<r) :
      ((old i).filter (fun e=>J.index e.date==j)).length ≤
        (k+1)*(if B.matrix R i j then 1 else 0) := by
    have comm : (old i).filter (fun e=>J.index e.date==j) =
        ((L.entries (R i)).filter (inSlab J j)).filter seen := by
      simp only [old,List.filter_filter,inSlab]
      apply List.filter_congr
      intro e _; simp [Bool.and_comm]
    rw [comm]
    by_cases hit : B.matrix R i j = true
    · simpa [hit,seen] using L.cell_repeats J R r i j cuts (unique i hi)
    · have vacant : (L.entries (R i)).filter (inSlab J j) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e m yes
        exact hit (List.any_eq_true.mpr ⟨e,m,yes⟩)
      simp [vacant, hit]
  have repeatBound : sum r (fun i=>(old i).length) ≤ (k+1)*mass (B.matrix R) r c := by
    rw [mass, ←sum_mul']
    apply sum_le_on
    intro i hi
    rw [bins (old i) (fun e=>J.index e.date) c (fun e m=>bounded _ hi e (List.mem_filter.mp m).1)]
    rw [rowSum, ←sum_mul']
    exact sum_le_on (fun j _ => cell i j hi)
  have split := sum_eq_on (n:=r) (f:=fun i=>(L.entries (R i)).length)
    (g:=fun i=>(L.newMarks J R r i).length+(old i).length)
    (fun i _=>partition_len (L.entries (R i)) seen)
  rw [split, sum_add']
  exact Nat.add_le_add (L.first_charge J R r D selected rows unique)
    (Nat.le_trans repeatBound (Nat.mul_le_mul_left (k+1) (B.rectangle r c R rows)))

end ReceiptRows
end Trace
end DequeSplay
