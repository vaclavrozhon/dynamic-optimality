import SplayLaminar.SparseWindows
import SplayTraversal.SparseColors

/-! The schedule tree contains precisely the requested ranks. Its reference
execution is used only for the static request dates and ancestor structure.
All measured paths below use the independent, possibly larger dictionary. -/
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section

structure PartialExecution where
  input : BinaryTree Nat
  initial : BinaryTree Nat
  inputBST : input.IsBST
  initialBST : initial.IsBST
  contains : ∀x∈input,x∈initial

namespace PartialExecution
variable (E : PartialExecution)
def skeleton : Execution := ⟨E.input,E.input,E.inputBST,E.inputBST,fun _=>Iff.rfl⟩
abbrev dates := E.skeleton.dates
abbrev word := E.skeleton.word

theorem present (i : Fin E.dates) : E.word i∈E.initial :=
  E.contains _ (request_in (E.skeleton.row_mem i.isLt))

def fee (z : Nat×Nat) := if ht:z.1 < E.dates then
    if z.2∈Gap.receiverSet E.initial E.word ⟨z.1,ht⟩ then 1 else 0 else 0

def scene (D : Finset Nat) :=
  E.skeleton.sparseScene E.initial E.initialBST E.present D E.fee

theorem sites_mem {D : Finset Nat} {t y : Nat} :
    (t,y)∈(E.scene D).sites ↔ ∃ht : t<E.dates,
      y∈visited (splaySeq E.initial E.word (⟨t,ht⟩ : Fin E.dates).castSucc) (E.word ⟨t,ht⟩) ∧
      InComponent E.word ⟨t,ht⟩ y := by
  change (t,y)∈E.skeleton.sparseSites E.initial ↔ _
  rw [E.skeleton.sparseSites_mem]
  exact exists_congr (fun ht=>E.skeleton.componentHits_mem)

theorem site_row {D : Finset Nat} {i : Fin E.dates} {y : Nat} :
    (i.val,y)∈(E.scene D).sites ↔
      y∈visited (splaySeq E.initial E.word i.castSucc) (E.word i) ∧ InComponent E.word i y := by
  rw [E.sites_mem]
  exact ⟨fun ⟨_,h⟩=>h,fun h=>⟨i.isLt,h⟩⟩

theorem rowHits_iff (i : Fin E.dates) (lo hi y : Nat) :
    y∈SplayTraversal.Fringe.rowHits E.initial E.word i lo hi ↔
      y∈visited (splaySeq E.initial E.word i.castSucc) (E.word i) ∧ lo≤y ∧ y≤hi := by
  simp [SplayTraversal.Fringe.rowHits,SplayTraversal.Fringe.hitsIn,SplayTraversal.Fringe.inRange]

end PartialExecution
end
end SplayLaminar.Preorder
