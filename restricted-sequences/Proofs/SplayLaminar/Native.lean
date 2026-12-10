module
public import SplayLaminar.FrameFees
import all Solution.Ackermann
import Mathlib.Tactic

/-! Ordinary preorder sequence cost for the pinned implementation. Every
geometric and recursive quantity is built from the two input BSTs. The
three outstanding physical estimates are stated on their literal sites. -/
@[expose] public section
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset Classical Solution.Ackermann
noncomputable section
variable (H : Execution)

def allNames := H.input.toKeyList.toFinset
def allForks := H.forkNames H.allNames
def allRows := range H.dates
def subsetScene (R : Finset Nat) := H.scene (H.forkNames R) H.physicalFee
def fullScene := H.subsetScene H.allNames

theorem all_closed : H.Closed H.allNames := by
  intro q qm _ _ _
  exact List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (request_in qm))

theorem rows_all : H.rowsOf H.allNames=H.allRows := by
  apply filter_eq_self.2
  intro t tm
  exact List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (request_in (H.row_mem (mem_range.1 tm))))

theorem native_retained (R : Finset Nat) (closed : H.Closed R) (a b : Nat)
    (localCost : (H.subsetScene R).Primitive b)
    (expansion : H.visitVolume R≤2^a*(H.dates+(H.rowsOf R).card+
      H.historical (H.rowsOf R)+(H.subsetScene R).account.cost)) :
    ∀j,H.visitVolume R ≤ 2^(a+1)*H.dates+2^(2*(a+BaseExponent b j+4))*
      ((H.rowsOf R).card+H.historical (H.rowsOf R)+
      ((H.forkNames R).card+1)*SplayLaminar.row j (2*(H.forkNames R).card+1)) :=
  H.retained_real closed H.physicalFee b a _ localCost
    (H.old_budget _ _ (H.kept_by_closed closed)) expansion

theorem native_full (a b c : Nat) (positive : 1≤H.dates)
    (localCost : H.fullScene.Primitive b)
    (history : H.historical H.allRows≤2^c*H.dates)
    (expansion : H.rowCost H.allRows≤2^a*(H.dates+H.dates+
      H.historical H.allRows+H.fullScene.account.cost)) :
    splay.sequence_cost H.initial H.word+H.dates≤
      (2^((2*a+4*b+c+40)*alpha0 (2*H.allForks.card+1))*H.dates : Nat) := by
  have rows := H.rows_all
  have natural := H.named_real H.all_closed H.physicalFee a b c (H.historical H.allRows)
    positive localCost (H.old_budget _ _ (H.kept_subset _)) history (by
      simpa only [visitVolume,rows,allRows,card_range,fullScene,subsetScene] using expansion)
  change H.rowCost (H.rowsOf H.allNames)≤_ at natural
  rw [rows] at natural
  rw [←H.actual_cost]
  exact_mod_cast natural

#print axioms native_retained
#print axioms native_full
end
end SplayLaminar.Preorder.Execution
