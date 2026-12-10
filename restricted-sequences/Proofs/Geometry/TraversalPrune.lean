import Geometry.TraversalFringe
import Geometry.BranchLinear

/-! Choosing all vertices above a given fork-count threshold yields a genuine
connected upper tree. Its terminal high subtrees have disjoint fork budgets. -/
namespace DequeSplit.Fringe
open DequeSplit
namespace Cut

def high : Cut → Tree
  | .empty | .port _ _ _ _ => .nil
  | .node l s d r => .node l.high s d r.high

def retain (t : Nat) : Tree → Cut
  | .nil => .empty
  | .node l s d r =>
    if t < (Tree.node l s d r).branchCount then
      .node (retain t l) s d (retain t r)
    else .port l s d r

@[simp] theorem retain_fine (t : Nat) (T : Tree) : (retain t T).fine=T := by
  induction T <;> simp_all [retain,fine]; split <;> simp_all [fine]

theorem retain_inactive (t : Nat) (T : Tree) (le : T.branchCount≤t) :
    (retain t T).high=.nil := by
  cases T <;> simp [retain,Nat.not_lt_of_le le,high]

@[simp] theorem high_size_pos (t : Nat) (T : Tree) :
    0<(retain t T).high.size ↔ t<T.branchCount := by
  cases T with
  | nil => simp [retain,high,Tree.size,Tree.branchCount]
  | node l s d r =>
    by_cases yes : t<(Tree.node l s d r).branchCount
    · simp [retain,yes,high,Tree.size]; omega
    · simp [retain,yes,high,Tree.size]

theorem high_size_le (F : Cut) : F.high.size≤F.fine.size := by
  induction F <;> simp_all [high,fine,Tree.size] <;> omega

theorem high_fork_reserve (t : Nat) (T : Tree) :
    (if t<T.branchCount then ((retain t T).high.branchCount+1)*(t+1) else 0) ≤ T.branchCount := by
  induction T with
  | nil => simp [Tree.branchCount]
  | node l s d r ih jh =>
    by_cases q : t<(Tree.node l s d r).branchCount
    · simp only [q,ite_true,retain,high]
      by_cases ql : t<l.branchCount <;> by_cases qr : t<r.branchCount
      · simp only [ql,qr,ite_true] at ih jh
        have lpos := (high_size_pos t l).2 ql
        have rpos := (high_size_pos t r).2 qr
        have keep : (1+(retain t l).high.branchCount+(retain t r).high.branchCount+1)*(t+1) =
            ((retain t l).high.branchCount+1)*(t+1)+((retain t r).high.branchCount+1)*(t+1) := by
          rw [←Nat.add_mul]
          congr 1; omega
        simpa only [Tree.branchCount,lpos,rpos,and_self,ite_true,keep] using
          (show ((retain t l).high.branchCount+1)*(t+1)+((retain t r).high.branchCount+1)*(t+1) ≤
            (if 0<l.size ∧ 0<r.size then 1 else 0)+l.branchCount+r.branchCount from by omega)
      · have inactive := retain_inactive t r (Nat.le_of_not_gt qr)
        simp only [ql,ite_true] at ih
        simp only [Tree.branchCount,inactive,Tree.size,Nat.lt_irrefl,and_false,ite_false,Nat.zero_add,Nat.add_zero]
        omega
      · have inactive := retain_inactive t l (Nat.le_of_not_gt ql)
        simp only [qr,ite_true] at jh
        simp only [Tree.branchCount,inactive,Tree.size,Nat.lt_irrefl,false_and,ite_false,Nat.zero_add,Nat.add_zero]
        omega
      · have il := retain_inactive t l (Nat.le_of_not_gt ql)
        have ir := retain_inactive t r (Nat.le_of_not_gt qr)
        simp only [Tree.branchCount,il,ir,Tree.size,Nat.lt_irrefl,and_self,ite_false,Nat.zero_add,Nat.add_zero,
          Nat.one_mul] at *
        omega
    · simp [q]

theorem high_fork_charge (t : Nat) (T : Tree) :
    (retain t T).high.branchCount*(t+1) ≤ T.branchCount := by
  have h := high_fork_reserve t T
  by_cases q : t<T.branchCount
  · simp only [q,ite_true,Nat.add_mul,Nat.one_mul] at h; omega
  · simp [retain_inactive _ _ (Nat.le_of_not_gt q),Tree.branchCount]

/-- A target which is light by fork count can lose at most one unit of
dyadic rank upon charging all of its forks to the parent. -/
theorem surplus_pow (T : Tree) (k : Nat) (small : T.branchCount<2^k) :
    T.branchSurplus ≤ T.branchCount*k := by
  induction T generalizing k with
  | nil => simp [Tree.branchSurplus,Tree.branchCount]
  | node l s d r ih jh =>
    let B := (Tree.node l s d r).branchCount
    have dims : l.branchCount+r.branchCount≤B := by
      dsimp [B,Tree.branchCount]
      omega
    have sl : l.branchCount<2^k := by omega
    have sr : r.branchCount<2^k := by omega
    cases k with
    | zero =>
      simp only [Nat.pow_zero] at small sl sr
      have il := ih 0 sl
      have ir := jh 0 sr
      simp only [Nat.mul_zero] at il ir ⊢
      simp [Tree.branchSurplus,show l.branchCount=0 by omega,show l.branchSurplus=0 by omega,
        show r.branchSurplus=0 by omega]
    | succ k =>
      have bound : B<2^k*2 := by simpa [B,Nat.pow_succ] using small
      by_cases le : l.branchCount≤r.branchCount
      · have light : l.branchCount<2^k := by omega
        have h := ih k light
        have j := jh (k+1) sr
        have total := Nat.mul_le_mul_right (k+1) dims
        rw [Nat.add_mul,Nat.mul_add l.branchCount] at total
        simp only [Tree.branchSurplus,Nat.min_eq_left le]
        change _ ≤ B*(k+1); omega
      · have lr : r.branchCount≤l.branchCount := by omega
        have light : r.branchCount<2^k := by omega
        have h := ih (k+1) sl
        have j := jh k light
        have total := Nat.mul_le_mul_right (k+1) dims
        rw [Nat.add_mul,Nat.mul_add r.branchCount] at total
        simp only [Tree.branchSurplus,Nat.min_eq_right lr]
        change _ ≤ B*(k+1); omega

end Cut
end DequeSplit.Fringe
