import Splay.ScalarCrossings

/-! Uniform linear total comparison bound for the static threshold process.
The induction changes the number of positions and the shallowness parameter. -/
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
namespace Partition
variable {n d : ℕ} (D : Partition n) (P : Program n d)

def enough (t : ℕ) := P.count t≤4*(D.kept (P.batch t)).card

instance enoughDecider (t : ℕ) : Decidable (D.enough P t) := by unfold enough; infer_instance

def shrinkCount (t : ℕ) := if D.enough P t then (D.kept (P.batch t)).card else 0

def shrink : Program D.total (4*d) where
  field := D.field P.field
  count := D.shrinkCount P
  batch t := by
    unfold shrinkCount
    split <;> rename_i enough
    · exact D.transfer (P.batch t) (D.kept (P.batch t))
        (fun _ m=>(D.mem_kept (P.batch t)).mp m) (by
          have h := Nat.mul_le_mul_left d enough
          simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)
    · exact Batch.empty _ _ _

private theorem estimate_row (dp : 0<d) (slots : D.slots=16*d) (t : ℕ) :
    P.count t ≤ (if 0<P.count t then 16 else 0)+4*(P.locals D.size t).card+4*(D.shrink P).count t := by
  classical
  let B := P.batch t
  have split := D.cover B
  have early := D.below_cap B
  have crowd := D.crowd_cap B
  rw [slots] at crowd
  have limit : (D.crowded B).card*16≤P.count t := by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dp
    convert crowd using 1 <;> ring
  have eq : D.interior B=P.locals D.size t := rfl
  rw [←eq]
  by_cases zero : P.count t=0
  · omega
  simp only [Nat.pos_of_ne_zero zero,ite_true]
  by_cases good : D.enough P t
  · have keep : (D.shrink P).count t=(D.kept B).card := by simp [shrink,shrinkCount,good,B]
    change P.count t≤4*(D.kept B).card at good
    rw [keep]; omega
  · have empty : (D.shrink P).count t=0 := by simp [shrink,shrinkCount,good]
    have thin : 4*(D.kept B).card<P.count t := Nat.lt_of_not_ge good
    rw [empty]; omega

theorem estimate (dp : 0<d) (slots : D.slots=16*d) (r : ℕ) :
    P.cost r≤256*d*n+4*(n*D.size)+4*(D.shrink P).cost r := by
  classical
  have a := sum_le_sum (s:=range r) (fun t _=>D.estimate_row P dp slots t)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at a
  have paid : (∑x∈range r, (if 0<P.count x then 16 else 0))=(P.paid r).card*16 := by
    simp [Program.paid,Finset.sum_ite]
  rw [paid] at a
  have b := P.paid_bill dp r
  have c := P.local_bill D.sizePos r
  change P.cost r≤_+_+4*(D.shrink P).cost r at a
  have scale : 16*(16*d*n)=256*d*n := by ring
  omega

end Partition
namespace Program
variable {n d : ℕ} (P : Program n d)

theorem crude (m : ℕ) : P.cost m≤n*(n+1) := by
  classical
  have each (t : ℕ) : P.locals (n+1) t=univ := by
    ext i; simp [locals,Nat.div_eq_of_lt (by have := ((P.batch t).p i).isLt; omega : ((P.batch t).p i).val<n+1),
      Nat.div_eq_of_lt (by have := ((P.batch t).z i).isLt; omega : ((P.batch t).z i).val<n+1)]
  have h := P.local_bill (show 0<n+1 by omega) m
  simpa [cost,each] using h

theorem linear (dp : 0<d) (m : ℕ) : P.cost m≤200000*d*n := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases tiny : n<32768*d
    · have := P.crude m
      exact le_trans this (by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_right n (by omega))
    · let D : Partition n := ⟨32768*d,16*d,by omega,by omega,by omega⟩
      have nn : 0<n := D.npos
      have sizeEq : D.size=32768*d := rfl
      have slotsEq : D.slots=16*d := rfl
      have shrink : 1024*D.total≤n := by
        have div := Nat.div_mul_le_self (n-1) D.size
        have bound : D.blocks * D.size≤2*n := by
          unfold Partition.blocks
          rw [Nat.add_mul,Nat.one_mul]
          omega
        have mult : 2*(1024*D.total)=D.blocks*D.size := by
          unfold Partition.total; rw [slotsEq,sizeEq]; ring
        omega
      have less : D.total<n := by omega
      have recur := ih D.total less (D.shrink P) (by omega : 0<4*d)
      have first := D.estimate P dp slotsEq m
      have small := Nat.mul_le_mul_left (200000*d) shrink
      rw [sizeEq] at first
      nlinarith

end Program
end
end DequeSplay.ScalarMatching

