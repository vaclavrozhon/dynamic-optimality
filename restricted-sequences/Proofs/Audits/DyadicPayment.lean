import Audits.PhysicalSpan

/-! Directly paid true Greedy contacts from the uniform single-bin estimate.
The row term is charged across all bin indices and a physical FAR incidence
contributes to only the bin of its own key. -/

namespace DequeTransport.Trace

def activityBin (n : Nat) : Nat := if n≤1 then 0 else (n-1).log2 + 1

theorem activityBin_le_of_le_pow {n k : Nat} (h : n≤2^k) : activityBin n≤k := by
  unfold activityBin
  split
  · omega
  · have l : (n-1).log2<k := (Nat.log2_lt (by omega)).2 (by omega)
    omega

private def total (xs : List α) (weight : α→Nat) := (xs.map weight).sum

private theorem pointwise (xs : List α) (f g : α→Nat) (h : ∀x∈xs, f x≤g x) :
    total xs f≤total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have a := h _ List.mem_cons_self
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

private theorem addTotals (xs : List α) (f g : α→Nat) :
    total xs (fun x => f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total] at *; omega

private theorem scaleTotal (xs : List α) (f : α→Nat) (c : Nat) :
    total xs (fun x => c * f x)= c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simpa [total,Nat.mul_add] using congrArg (fun z => c * f a+z) ih

private theorem swapTotals (xs : List α) (ys : List β) (f : α→β→Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => induction ys with | nil => simp [total] | cons y ys ih => simpa [total] using ih
  | cons x xs ih =>
    change total ys (f x) + total xs (fun v => total ys (f v)) =
      total ys (fun y => f x y+total xs (fun v => f v y))
    rw [ih,addTotals]

private theorem singleMass (xs : List Nat) (nd : xs.Nodup) (k fee : Nat) :
    total xs (fun j => if k=j then fee else 0) = if k∈xs then fee else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    change (if k=x then fee else 0) + total xs (fun j => if k=j then fee else 0) = _
    rw [ih tail]
    by_cases e : k=x
    · subst k; simp [out]
    · simp [e]

private theorem countTotal (xs : List α) (p : α→Bool) :
    total xs (fun x => if p x then 1 else 0)=(xs.filter p).length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => cases e : p x <;> simp [total,List.filter,e] at * <;> omega

private theorem member_le_total (xs : List α) (f : α→Nat) {x : α} (mem : x∈xs) :
    f x≤total xs f := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change f x≤f y+total ys f
    rcases List.mem_cons.mp mem with h | h
    · subst x; omega
    · have := ih h; omega

def binPaid (T : Trace) (activity weight : Nat→Nat) (j : Nat) (e : Slot) : Bool :=
  decide (0<activity (T.key e) ∧ activityBin (activity (T.key e))=j ∧ j≤weight e.row)

def binResources (resources : List Nat) (j : Nat) : Nat :=
  (resources.map (fun u => if activityBin u=j then u else 0)).sum

private theorem resource_total (resources levels : List Nat) (nd : levels.Nodup) :
    total levels (binResources resources) ≤ resources.sum := by
  unfold binResources
  change total levels (fun j => total resources (fun u => if activityBin u=j then u else 0)) ≤ _
  rw [swapTotals]
  have bound := pointwise resources (fun u => total levels (fun j => if activityBin u=j then u else 0)) id (fun u _ => by
    rw [singleMass levels nd]
    split <;> simp)
  simpa [total] using bound

private theorem row_total (rows levels : List Nat) (nd : levels.Nodup) (w : Nat→Nat) :
    total levels (fun j => (rows.filter (fun r => decide (j≤w r))).length) ≤
      rows.length + (rows.map w).sum := by
  have sum : total rows (fun r => 1+w r) = rows.length+(rows.map w).sum := by
    induction rows with
    | nil => simp [total]
    | cons x xs ih => simp [total] at *; omega
  rw [←sum]
  have recast : (fun j => (rows.filter (fun r => decide (j≤w r))).length) =
      (fun j => total rows (fun r => if j≤w r then 1 else 0)) := by
    funext j
    simpa using (countTotal rows (fun r => decide (j≤w r))).symm
  rw [recast,swapTotals]
  apply pointwise
  intro r _
  have cap : levels.filter (fun j => decide (j≤w r)) ⊆ List.range (w r+1) := by
    intro j h; exact List.mem_range.mpr (by have b := (List.mem_filter.mp h).2; simp at b; omega)
  have size := List.Nodup.length_le_of_subset (nd.filter _) cap
  have count := countTotal levels (fun j => decide (j≤w r))
  simp only [decide_eq_true_eq] at count
  rw [count]
  simpa [Nat.add_comm] using size

/-- Sum of all exceptional raw cells. For each j the sole geometric input is
the estimate on that bin for the rows of weight at least j. The total FAR
budget enters with its individual multiplicity, even if a date is shared. -/
theorem dyadic_paid_cells (T : Trace) (activity weight : Nat→Nat) (resources : List Nat) (C : Nat)
    (bin : ∀ j, (T.edges.filter (T.binPaid activity weight j)).length ≤
      C*((List.range T.rowCount).filter (fun r => decide (j≤weight r))).length +
      C*binResources resources j) :
    (T.edges.filter (fun e => decide (activity (T.key e)≤2^weight e.row))).length ≤
      (T.edges.filter (fun e => decide (activity (T.key e)=0))).length +
        C*(T.rowCount+((List.range T.rowCount).map weight).sum+resources.sum) := by
  let binOf := fun e : Slot => activityBin (activity (T.key e))
  let levels := List.range (total T.edges binOf+1)
  let weak := fun e : Slot => decide (activity (T.key e)≤2^weight e.row)
  let zero := fun e : Slot => decide (activity (T.key e)=0)
  let fee := fun e j => if T.binPaid activity weight j e then 1 else 0
  have counts := pointwise T.edges (fun e => if weak e then 1 else 0)
    (fun e => (if zero e then 1 else 0)+total levels (fee e)) (by
      intro e he
      by_cases small : activity (T.key e)≤2^weight e.row
      · by_cases empty : activity (T.key e)=0
        · simp [weak,zero,empty]
        · have good : T.binPaid activity weight (binOf e) e := by
            simp [binPaid,binOf,show 0<activity (T.key e) by omega,activityBin_le_of_le_pow small]
          have cover : binOf e∈levels := List.mem_range.mpr (by have := member_le_total T.edges binOf he; omega)
          have paid := member_le_total levels (fee e) cover
          simp [weak,zero,small,empty,fee,good] at paid ⊢
          omega
      · simp [weak,small])
  rw [countTotal,addTotals,countTotal,swapTotals] at counts
  have sumFees : (fun j => total T.edges (fun e => fee e j)) =
      (fun j => (T.edges.filter (T.binPaid activity weight j)).length) := by
    funext j; exact countTotal .. 
  rw [sumFees] at counts
  have control := pointwise levels _ _ (fun j _ => bin j)
  rw [addTotals,scaleTotal,scaleTotal] at control
  have rows := row_total (List.range T.rowCount) levels List.nodup_range weight
  have cols := resource_total resources levels List.nodup_range
  simp only [List.length_range] at rows
  have strip := Nat.add_le_add (Nat.mul_le_mul_left C rows) (Nat.mul_le_mul_left C cols)
  change (T.edges.filter weak).length ≤ (T.edges.filter zero).length+_
  rw [Nat.mul_add]
  omega

/-- Conditional endpoint of the finite audit. The hypotheses before `bin` are
the activity ledger of the side, uniqueness of the source when F=0, and
domination by the maximum child of the actual parent. The sole remaining
counting input is the uniform single-bin physical calendar estimate. -/
theorem physical_logstar_bound (T : Trace) (L : T.Ledger) (activity weight : Nat→Nat)
    (C K : Nat)
    (dom : ∀ e∈T.edges, activity (T.key e)≤weight (T.release (T.key e)))
    (zero : (T.edges.filter (fun e => decide (activity (T.key e)=0))).length≤T.rowCount)
    (spending : ((List.range T.rowCount).map weight).sum≤(L.streams.map farCount).sum)
    (bin : ∀ j, (T.edges.filter (T.binPaid activity weight j)).length ≤
      C*((List.range T.rowCount).filter (fun r => decide (j≤weight r))).length +
      C*binResources (L.streams.map farCount) j) :
    (T.slots.filter (fun s => decide (weight s.row≤K))).length ≤
      22*((C+1)*(T.rowCount + L.streams.length + (L.streams.map farCount).sum))*
      (2*DequeSpan.bits (logStar K)+1) := by
  let u := (L.streams.map farCount).sum
  let n := T.rowCount + L.streams.length + u
  let q := (C+1)*n
  let k := 2*DequeSpan.bits (logStar K)+1
  have paid := T.dyadic_paid_cells activity weight (L.streams.map farCount) C bin
  have errors := T.growth_failure_transport weight activity dom
  have unmatched := T.unmatched_accounting L
  have trueBound := T.tower_selected_contacts L weight K
  have scale : q=C*n+n := by simp [q,Nat.add_mul]
  have budget : T.rowCount+((List.range T.rowCount).map weight).sum+u ≤ n+n := by
    dsimp [n,u]; omega
  have levelCost : C*(T.rowCount+((List.range T.rowCount).map weight).sum+u)≤C*n+C*n := by
    rw [←Nat.mul_add]; exact Nat.mul_le_mul_left C budget
  have maxBad : (T.growthFailures weight).length ≤5*q := by
    dsimp only [n,u] at scale
    dsimp only [n,u] at levelCost
    unfold boundary at errors
    omega
  have nBound : n≤q := by omega
  have head : n + (T.growthFailures weight).length ≤ 6*q := by omega
  have degree : 3*(2*T.rowCount + L.streams.length + (L.streams.map farCount).sum)+
      2*(T.growthFailures weight).length ≤ 16*q := by
    dsimp only [n,u] at nBound
    omega
  have nonzero : 0<k := by dsimp [k]; omega
  have extra : 6*q ≤ (6*q)*k := Nat.le_mul_of_pos_right _ nonzero
  have gain := Nat.add_le_add (Nat.le_trans head extra) (Nat.mul_le_mul_right k degree)
  rw [←Nat.add_mul] at gain
  have sides : 6*q+16*q=22*q := by omega
  rw [sides] at gain
  exact Nat.le_trans trueBound gain

end DequeTransport.Trace
