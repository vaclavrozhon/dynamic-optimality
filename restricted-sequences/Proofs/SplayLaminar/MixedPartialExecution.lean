import SplayLaminar.MixedSparseCalendar
import SplayLaminar.MixedCenterGeometry

/-! The oriented query tree and the dictionary searched by splay can have
different key sets. Only keys actually appearing on search paths are billed. -/
namespace SplayLaminar.Mixed
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section

structure PartialExecution where
  skeleton : Execution
  initial : BinaryTree Nat
  initialBST : initial.IsBST
  contains : ∀x∈skeleton.input,x∈initial

namespace PartialExecution
variable (E : PartialExecution)
abbrev input := E.skeleton.input
abbrev inputBST := E.skeleton.inputBST
abbrev dates := E.skeleton.dates
abbrev word := E.skeleton.word
abbrev queryState (i:Fin E.dates) := splaySeq E.initial E.word i.castSucc
abbrev truePath (i:Fin E.dates) := visited (E.queryState i) (E.word i)
def visits := ∑i : Fin E.dates,(E.truePath i).length
def footprint := SplayTraversal.Physical.Mixed.names E.initial E.word

theorem present (i:Fin E.dates) : E.word i∈E.initial :=
  E.contains _ (Preorder.request_in (E.skeleton.row_mem i.isLt))

def Active (i:Fin E.dates) (y:Nat) : Prop := E.skeleton.lo i≤y ∧ y≤E.skeleton.hi i
instance (i:Fin E.dates) (y:Nat) : Decidable (E.Active i y) := inferInstanceAs (Decidable (_ ∧ _))
def names (i:Fin E.dates) := (E.truePath i).toFinset.filter (E.Active i)

theorem mem_names {i:Fin E.dates} {y:Nat} : y∈E.names i ↔ y∈E.truePath i ∧ E.Active i y := by
  simp [names]

theorem active_component {i:Fin E.dates} {y:Nat} (a:E.Active i y) : InComponent E.word i y :=
  component_convex (E.skeleton.subtree_in_component i (E.skeleton.lo_mem i))
    (E.skeleton.subtree_in_component i (E.skeleton.hi_mem i)) a.1 a.2

theorem exterior_count :
    (∑i:Fin E.dates,((E.truePath i).toFinset.filter (fun y=>y<E.skeleton.lo i ∨ E.skeleton.hi i<y)).card)
    ≤ 15*E.dates+4*E.footprint.card :=
  E.skeleton.sparse_exterior_budget E.initial E.initialBST E.contains

end PartialExecution
end
end SplayLaminar.Mixed
#print axioms SplayLaminar.Mixed.PartialExecution.exterior_count
