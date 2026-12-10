import SplayLaminar.SparseProjection
import SplayLaminar.SparseInventory
import SplayLaminar.SparseEmptyGaps
import SplayLaminar.ProperGeometry
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

def forks := E.skeleton.allForks
def atom (y : Nat):=color E.forks y
def Alive (c t y : Nat) := E.atom y=c ∧ ∃i : Fin E.dates,t ≤ i.val ∧ E.Own i y

theorem owner_atom {i : Fin E.dates} {y : Nat} (own : E.Own i y) : E.atom y=E.atom (E.word i) :=
  E.own_color own E.skeleton.allNames

theorem live_current (i : Fin E.dates) (y : Nat) : InComponent E.word i y →
    E.Alive (E.atom y) i.val y := by
  intro present
  let pos : 0<E.dates:=Nat.zero_lt_of_lt i.isLt
  let j:=E.owner pos y
  have own : E.Own j y:=E.owner_spec pos y
  exact ⟨rfl,j,Nat.le_of_not_lt (fun late=>own.2 i late present),own⟩

theorem true_hit_of_live {i : Fin E.dates} {c y : Nat} (alive : E.Alive c i.val y)
    (seen : y∈E.skeleton.sparseHits E.initial i) : InComponent E.word i y := by
  obtain ⟨_,j,later,own⟩:=alive
  rcases later.eq_or_lt with same|ijt
  · exact Fin.ext same ▸ own.1
  · exact contained_future_hits E.initialBST E.present E.skeleton.avoids231 E.skeleton.word_injective
      (show i<j from ijt) own.1 seen

theorem own_rows_chain {s v : Fin E.dates} (sv : s<v) (same : E.atom (E.word s)=E.atom (E.word v)) :
    WholeSubtree (E.skeleton.row v.val).tree (E.skeleton.row s.val).tree := by
  apply E.skeleton.atom_chain E.skeleton.all_closed _ _ sv same
  · rw [E.skeleton.rows_all];exact mem_range.2 s.isLt
  · rw [E.skeleton.rows_all];exact mem_range.2 v.isLt

theorem live_at_own {i : Fin E.dates} {y : Nat} (same : E.atom y=E.atom (E.word i)) :
    E.Alive (E.atom (E.word i)) i.val y ↔ InComponent E.word i y := by
  refine ⟨?_,fun h=>same ▸ E.live_current i y h⟩
  rintro ⟨_,v,iv,own⟩
  rcases iv.eq_or_lt with eq|lt
  · exact Fin.ext eq ▸ own.1
  · apply (E.own_cell own i).2
    exact (E.own_rows_chain (show i<v from lt) (same.symm.trans (E.owner_atom own))).key_mem (request_key _)

theorem positive_after_own {s u : Fin E.dates} {y : Nat} (su : s<u)
    (live : E.Alive (E.atom (E.word s)) u.val y) (hit : y∈E.skeleton.sparseHits E.initial u) :
    WholeSubtree (E.skeleton.row u.val).tree (E.skeleton.row s.val).tree := by
  have on:=E.true_hit_of_live live hit
  obtain ⟨equ,v,uv,vOwn⟩:=live
  have x:=(E.own_cell vOwn u).1 on
  have sv:=E.own_rows_chain (su.trans_le uv) (equ.symm.trans (E.owner_atom vOwn))
  exact (E.skeleton.after su u.isLt).2 (E.word v) (sv.key_mem (request_key _)) x

theorem empty_daughter_owns {i : Fin E.dates} {y : Nat} (atI : InComponent E.word i y)
    (empty : ∀x∈(E.skeleton.row i.val).tree,¬SameDaughter y x (E.word i)) : E.Own i y := by
  refine ⟨atI,?_⟩
  intro u iu future
  have root:=(E.skeleton.requested_component_iff i (request_in (E.skeleton.row_mem u.isLt))).1
    (common_cell_source iu E.skeleton.word_injective atI future)
  apply empty (E.word u) root
  rcases lt_or_gt_of_ne (E.skeleton.word_injective.ne iu.ne) with lt|gt
  · exact .inr ⟨future.1 i iu lt,lt⟩
  · exact .inl ⟨future.2 i iu gt,gt⟩

theorem extended_nonfork {s u : Fin E.dates} {c y : Nat} (su : s<u)
    (live : E.Alive c u.val y) (same : E.atom (E.word s)=c) :
    ¬ Execution.isFork E.skeleton.allNames (E.skeleton.row s.val) := by
  intro fork
  have marked := (E.skeleton.marked_here (E.skeleton.row_mem s.isLt)).2 fork
  have eq : y=E.word s := source_marked_eq E.forks marked (live.1.trans same.symm)
  obtain ⟨_,v,uv,vOwn⟩:=live
  have sv : s<v:=su.trans_le uv
  have atV : InComponent E.word v y:=vOwn.1
  rw [eq] at atV
  exact prior_not_current E.skeleton.word_injective sv atV

private theorem true_fork {s : Fin E.dates} {l r : Nat} (left : l∈(E.skeleton.row s.val).left)
    (right : r∈(E.skeleton.row s.val).right) : Execution.isFork E.skeleton.allNames (E.skeleton.row s.val) := by
  let q:=E.skeleton.row s.val
  have xn (a : Nat) (h : a∈q.tree) : a∈E.skeleton.allNames :=
    List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 ((request_branch (E.skeleton.row_mem s.isLt)).key_mem h))
  exact ⟨xn _ (request_key _),⟨l,xn _ (mem_node_iff.2 (.inr (.inl left))),left⟩,
    r,xn _ (mem_node_iff.2 (.inr (.inr right))),right⟩

theorem positive_forces_right {s u : Fin E.dates} {y : Nat} (su : s<u)
    (live : E.Alive (E.atom (E.word s)) u.val y) (hit : y∈E.skeleton.sparseHits E.initial u)
    (right : E.atom (E.word s)<E.atom (E.word u)) :
    (∃v,v∈(E.skeleton.row s.val).right) ∧ ∀v,v∉(E.skeleton.row s.val).left := by
  have sub:=E.positive_after_own su live hit
  have order : E.word s<E.word u:=lt_of_not_ge (fun bad=>right.not_ge (color_mono _ bad))
  have rmem:=((E.skeleton.source_side s.isLt (sub.key_mem (request_key _))).2).1 order
  exact ⟨⟨_,rmem⟩,fun _ h=>E.extended_nonfork su live rfl (E.true_fork h rmem)⟩

theorem positive_forces_left {s u : Fin E.dates} {y : Nat} (su : s<u)
    (live : E.Alive (E.atom (E.word s)) u.val y) (hit : y∈E.skeleton.sparseHits E.initial u)
    (left : E.atom (E.word u)<E.atom (E.word s)) :
    (∃v,v∈(E.skeleton.row s.val).left) ∧ ∀v,v∉(E.skeleton.row s.val).right := by
  have sub:=E.positive_after_own su live hit
  have order : E.word u<E.word s:=lt_of_not_ge (fun bad=>left.not_ge (color_mono _ bad))
  have lmem:=((E.skeleton.source_side s.isLt (sub.key_mem (request_key _))).1).1 order
  exact ⟨⟨_,lmem⟩,fun _ h=>E.extended_nonfork su live rfl (E.true_fork lmem h)⟩

#print axioms live_at_own
#print axioms positive_forces_right
#print axioms positive_forces_left
end
end SplayLaminar.Preorder.PartialExecution
