import SplayLaminar.AtomPhases
import SplayLaminar.NativePrimitive
import Mathlib.Tactic

/-! Ordinary bottom-up Splay on a true query-tree preorder.
The one-arm summable-matching estimate is the only additional premise.
The physical dictionary consists of the same arbitrary natural-number
keys in the two BSTs. The bound counts the root visit on every search. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary Finset Classical Solution.Ackermann
noncomputable section
variable (H : Execution)

def expansionExponent (C : Nat) := Nat.clog 2 (1024*(C+1))+3

theorem retained_expansion {C : Nat} (primitive : ArmWord.Summable C) {R : Finset Nat} (closed : H.Closed R) :
    H.visitVolume R ≤ 2^(expansionExponent C)*(H.dates+(H.rowsOf R).card+
      H.historical (H.rowsOf R)+(H.subsetScene R).account.cost) := by
  let a:=Nat.clog 2 (1024*(C+1))
  have atm:=H.sum_atom_bounds R a (fun c _=> (H.native_atom_linear primitive closed c).trans
    (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1<2) _)))
  exact H.expand_via_atoms R (a+2) atm

theorem retained_from_summable {C : Nat} (primitive : ArmWord.Summable C) {R : Finset Nat} (closed : H.Closed R) :
    ∀j,H.visitVolume R ≤ 2^(expansionExponent C+1)*H.dates+
      2^(2*(expansionExponent C+BaseExponent 5 j+4))*((H.rowsOf R).card+H.historical (H.rowsOf R)+
        ((H.forkNames R).card+1)*SplayLaminar.row j (2*(H.forkNames R).card+1)) :=
  H.native_retained R closed _ 5 (H.native_primitive _) (H.retained_expansion primitive closed)

theorem full_from_summable {C : Nat} (primitive : ArmWord.Summable C) :
    splay.sequence_cost H.initial H.word+H.dates ≤
      (2^((2*expansionExponent C+63)*alpha0 (2*H.allForks.card+1))*H.dates : Nat) := by
  by_cases positive : 1≤H.dates
  · apply H.full_after_fringe _ positive
    have bill:=H.retained_expansion primitive H.all_closed
    simpa only [visitVolume,H.rows_all,allRows,card_range,fullScene] using bill
  · have zero : H.dates=0:=by omega
    rw [←H.actual_cost]
    simp [rowCost,zero]

#print axioms retained_expansion
#print axioms retained_from_summable
#print axioms full_from_summable
end
end SplayLaminar.Preorder.Execution
