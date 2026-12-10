import Splay.CohortBudgetDyadic
import Splay.CohortBudgetLinear
import Splay.ReceiptCuts

/-! Actual target-sensitive receipt rectangles, restricted by physical
promotion count. The dyadic bins are summed without a largest-height factor. -/
namespace DequeSplay
open CohortBudget DequeHorizontal
namespace Trace

noncomputable def activity (H : Trace) (x : Nat) := (H.farTimes x).length

theorem activity_le (H : Trace) (x : Nat) : H.activity x ≤ H.n := by
  classical
  simpa [activity,farTimes] using
    (List.length_filter_le (fun t => decide ((H.op t).Far x)) (List.range H.n))

theorem activity_budget (H : Trace) : bill (List.range H.n) (fun x => 1+H.activity x) ≤ 2*H.n := by
  classical
  have far (x : Nat) : H.activity x =
      bill (List.range H.n) (fun t => if (H.op t).Far x then 1 else 0) := by
    simp [activity,farTimes,filter_len]
  have byDate (t : Nat) : bill (List.range H.n) (fun x => if (H.op t).Far x then 1 else 0) ≤ 1 := by
    cases h : H.op t with
    | push x => simp [Op.Far,bill]
    | pop x => simp [Op.Far,bill]
    | shift y =>
      simp only [Op.Far,Op.shift.injEq,reduceCtorEq,or_false]
      rw [one_bin]; split <;> omega
    | pushMax y =>
      simp only [Op.Far,Op.pushMax.injEq,reduceCtorEq,false_or]
      rw [one_bin]; split <;> omega
  rw [bill_add]
  rw [show H.activity = fun x => bill (List.range H.n) (fun t => if (H.op t).Far x then 1 else 0) from funext far]
  rw [bill_swap]
  have total := bill_mono (xs:=List.range H.n) (fun t _ => byDate t)
  have fees : bill (List.range H.n) (fun _ => 1) = H.n := by simp [bill]
  rw [fees] at total ⊢
  omega

namespace ReceiptRows
variable {H : Trace} {k K : Nat}

noncomputable def byRank (L : H.ReceiptRows k K) (j : Nat) : H.ReceiptRows k (2^(j+1)) where
  entries p := (L.entries p).filter (fun e => rank H.activity e.target == j)
  owner p e m := L.owner p e (List.mem_filter.mp m).1
  order p := (L.order p).filter _
  lag := by
    intro p e m
    have orig := L.lag p e (List.mem_filter.mp m).1
    exact Nat.lt_of_le_of_lt (((List.filter_sublist ..).filter _).length_le) orig
  activity := by
    intro p e m
    have jv : rank H.activity e.target = j := by simpa using (List.mem_filter.mp m).2
    have high := Nat.lt_log2_self (n:=1+H.activity e.target)
    change (1+H.activity e.target).log2 = j at jv
    rw [jv] at high
    change H.activity e.target ≤ _
    omega

def rectCoeff (k : Nat) := (k+1)*(k+1)*(40*chunkCoefficient+1)

theorem layer_price (L : H.ReceiptRows k K) (j : Nat)
    (unique : ∀ p<H.n, ((L.entries p).map Receipt.target).Nodup) :
    bill (donors H.activity H.n j) (fun p => ((L.byRank j).entries p).length) ≤
      bill (targets H.activity H.n j) H.activity +
        rectCoeff k*2^j*(donors H.activity H.n j).length := by
  classical
  let ds := donors H.activity H.n j
  let D := targets H.activity H.n j
  have ord : ds.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have selected : ∀ p∈ds, ∀ e∈(L.byRank j).entries p, e.target∈D := by
    intro p _ e m
    have eq := (List.mem_filter.mp m).2
    have valid := e.valid
    have targetBound := (H.exact_death (by omega : e.donor+1≤H.n) (Forest.root_mem e.released)).1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr targetBound,eq⟩
  have uq : ∀p∈ds, ((((L.byRank j).entries p).map Receipt.target).Nodup) := by
    intro p m
    have mp := List.mem_range.mp (List.mem_filter.mp m).1
    exact List.pairwise_map.mpr ((List.pairwise_map.mp (unique p mp)).filter _)
  have est := (L.byRank j).on_donors ds ord D selected uq
  change bill ds _ ≤ bill D H.activity + _ at est
  change bill ds _ ≤ bill D H.activity + rectCoeff k*2^j*ds.length
  by_cases empty : ds=[]
  · simp [empty]
  · have dp : 0<ds.length := List.length_pos_iff.mpr empty
    have pp : 0<2^j := Nat.two_pow_pos j
    have cpos : 0 < chunkCoefficient := by decide
    have upper : (2^(j+1)+2)*(ds.length+1) ≤ 8*2^j*ds.length := by
      have s1 : 2^(j+1)+2 ≤ 4*2^j := by rw [pow_succ]; omega
      have s2 : ds.length+1 ≤ 2*ds.length := by omega
      exact (Nat.mul_le_mul s1 s2).trans_eq (by ring)
    have cheap : ds.length ≤ 2^j*ds.length := by
      simpa using (Nat.mul_le_mul_right ds.length (show 1≤2^j by omega))
    have price : (5*chunkCoefficient)*((2^(j+1)+2)*(ds.length+1))+ds.length ≤
        (40*chunkCoefficient+1)*(2^j*ds.length) := by
      have n := Nat.mul_le_mul_left (5*chunkCoefficient) upper
      nlinarith only [n,cheap]
    have out := Nat.mul_le_mul_left (k+1) (Nat.mul_le_mul_left (k+1) price)
    have eq : (k+1)*((k+1)*((40*chunkCoefficient+1)*(2^j*ds.length))) =
        rectCoeff k*2^j*ds.length := by unfold rectCoeff; ring
    rw [eq] at out
    exact est.trans (Nat.add_le_add_left out _)

noncomputable def nonGrowingMarks (L : H.ReceiptRows k K) (p : Nat) :=
  (L.entries p).filter (fun e => decide (rank H.activity e.target ≤ rank H.activity p))

theorem nonGrowing_total (L : H.ReceiptRows k K)
    (unique : ∀ p<H.n, ((L.entries p).map Receipt.target).Nodup) :
    bill (List.range H.n) (fun p => (L.nonGrowingMarks p).length) ≤
      (1+2*rectCoeff k)*(2*H.n) := by
  classical
  let cap := H.n+1
  let D := fun j => targets H.activity H.n j
  let R := fun j => donors H.activity H.n j
  let grouped := fun j => bill (R j) (fun p => ((L.byRank j).entries p).length)
  have localMass (p : Nat) :
      (L.nonGrowingMarks p).length =
      bill (List.range cap) (fun j => if j≤rank H.activity p then ((L.byRank j).entries p).length else 0) := by
    let xs := L.nonGrowingMarks p
    let lvl := fun e : H.Receipt => rank H.activity e.target
    have bound : ∀e∈xs, lvl e<cap := by
      intro e _
      have b := H.activity_le e.target
      have a : (1+H.activity e.target).log2 < 1+H.activity e.target :=
        (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
      dsimp [lvl,cap,rank]; omega
    rw [←sum_layers xs lvl cap bound]
    unfold bill
    congr 1
    apply List.map_congr_left
    intro j _
    by_cases hj : j≤rank H.activity p
    · rw [if_pos hj]
      congr 1
      simp only [xs,nonGrowingMarks,List.filter_filter,byRank]
      apply List.filter_congr
      intro e _
      by_cases he : lvl e=j <;> simp_all [lvl]
    · rw [if_neg hj]
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro e mem test
      have m := (List.mem_filter.mp mem).2
      have eJ : lvl e=j := by simpa using test
      simp only [decide_eq_true_eq] at m
      dsimp [lvl] at eJ
      omega
  have all : bill (List.range H.n) (fun p => (L.nonGrowingMarks p).length) =
      bill (List.range cap) grouped := by
    simp_rw [localMass]
    rw [bill_swap]
    unfold grouped R donors
    simp only [bill_filter,decide_eq_true_eq]
  rw [all]
  have p := bill_mono (xs:=List.range cap) (fun j _ => L.layer_price j unique)
  have mult : (fun j => rectCoeff k*2^j*(R j).length) =
      (fun j => rectCoeff k*(2^j*(R j).length)) := by funext j; ring
  change bill (List.range cap) grouped ≤ bill (List.range cap) (fun j=>bill (D j) H.activity +
    rectCoeff k*2^j*(R j).length) at p
  rw [bill_add,mult,bill_mul] at p
  have d := target_bank H.activity H.n cap
  have a := Nat.mul_le_mul_left (rectCoeff k) (donor_bank H.activity H.n cap)
  have f := H.activity_budget
  have b : bill (List.range H.n) H.activity ≤ bill (List.range H.n) (fun x => 1+H.activity x) :=
    bill_mono (fun _ _ => by omega)
  dsimp only [D,R] at p
  nlinarith only [p,d,a,b,f,Nat.mul_le_mul_left (2*rectCoeff k) f]

end ReceiptRows
end Trace
end DequeSplay
