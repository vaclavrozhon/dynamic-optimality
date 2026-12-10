import SplayLaminar.MixedHullProjection

namespace SplayLaminar.Mixed.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
variable (E:PartialExecution)

def Global (y:Nat) := HullProjection.Hull E.input y
def project (_:0<E.dates) (y:Nat) := HullProjection.rank E.input y

theorem global_of_active {i:Fin E.dates} {y:Nat} (a:E.Active i y) : E.Global y := by
  have sub:=Preorder.request_branch (E.skeleton.row_mem i.isLt)
  exact ⟨⟨_,sub.key_mem (E.skeleton.lo_mem i),a.1⟩,
    ⟨_,sub.key_mem (E.skeleton.hi_mem i),a.2⟩⟩

theorem project_cell (pos:0<E.dates) (i:Fin E.dates) (y:Nat) (global:E.Global y) :
    E.Active i y ↔ E.project pos y∈(E.skeleton.row i.val).tree := by
  rw [project,HullProjection.rank_cell (Preorder.request_branch (E.skeleton.row_mem i.isLt)) E.inputBST global]
  exact ⟨fun a=>⟨⟨_,E.skeleton.lo_mem i,a.1⟩,⟨_,E.skeleton.hi_mem i,a.2⟩⟩,
    fun ⟨⟨_,ma,ay⟩,⟨_,mb,yb⟩⟩=>⟨(E.skeleton.subtree_bounds i ma).1.trans ay,
      yb.trans (E.skeleton.subtree_bounds i mb).2⟩⟩

theorem project_mono (pos:0<E.dates) : Monotone (E.project pos) :=
  HullProjection.rank_mono E.inputBST

theorem project_fixed (pos:0<E.dates) (i:Fin E.dates) : E.project pos (E.word i)=E.word i :=
  HullProjection.rank_fixed E.inputBST (Preorder.request_in (E.skeleton.row_mem i.isLt))

theorem project_mem (pos:0<E.dates) (y:Nat) : E.project pos y∈E.input :=
  HullProjection.rank_mem (Preorder.request_in (E.skeleton.row_mem pos)) y

def owner (pos:0<E.dates) (y:Nat) : Fin E.dates :=
  let z:=E.skeleton.query_date (E.project_mem pos y)
  ⟨z.choose,z.choose_spec.1⟩

theorem word_owner (pos:0<E.dates) (y:Nat) : E.word (E.owner pos y)=E.project pos y :=
  (E.skeleton.query_date (E.project_mem pos y)).choose_spec.2

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.project_cell
