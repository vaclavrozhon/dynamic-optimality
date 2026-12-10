import SplayLaminar.SparseAtomLife
import SplayLaminar.RetainedCut

/-! Every physical key, including a never-requested dictionary key, uses
its order-preserving sparse owner to participate in a retained fork atom.
All visits continue to refer to the genuine unfiltered original word. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset Classical
noncomputable section
variable (E:PartialExecution) (pos:0<E.dates)

abbrev Live (R:Finset Nat) (c t y:Nat) := E.skeleton.Alive R c t (E.project pos y)
abbrev RealPath (i:Fin E.dates) := E.skeleton.sparseHits E.initial i

theorem projection_requested (y:Nat) : E.project pos y∈E.input :=
  request_in (E.skeleton.row_mem (E.owner pos y).isLt)

theorem live_touch_cell {R:Finset Nat} {c y:Nat} {i:Fin E.dates}
    (alive:Live E pos R c i.val y) (hit:y∈RealPath E i) : InComponent E.word i y := by
  obtain ⟨_,v,vm,iv,owner⟩:=alive
  have vok:=mem_range.1 (mem_filter.1 vm).1
  let t:Fin E.dates:=⟨v,vok⟩
  have future:InComponent E.word t y:=(E.project_cell pos t y).2 (owned_inside owner)
  rcases iv.eq_or_lt with eq|lt
  · exact (Fin.ext eq : i=t) ▸ future
  · exact contained_future_hits E.initialBST E.present E.skeleton.avoids231 E.skeleton.word_injective
      (show i<t from lt) future hit

theorem retained_ancestor {R:Finset Nat} {t u y:Nat} (um:u∈E.skeleton.rowsOf R) (tu:t≤u)
    (owner:Owns R (E.skeleton.row u) y) (here:y∈(E.skeleton.row t).tree) :
    WholeSubtree (E.skeleton.row u).tree (E.skeleton.row t).tree := by
  rcases tu.eq_or_lt with eq|lt
  · rw [eq];exact .root
  · exact (E.skeleton.after lt (mem_range.1 (mem_filter.1 um).1)).2 _ here (owned_inside owner)

theorem retained_row {R:Finset Nat} (closed:E.skeleton.Closed R) {c y:Nat} {i:Fin E.dates}
    (alive:Live E pos R c i.val y) (hit:y∈RealPath E i) : i.val∈E.skeleton.rowsOf R := by
  have here:=(E.project_cell pos i y).1 (live_touch_cell E pos alive hit)
  obtain ⟨_,v,vm,iv,owner⟩:=alive
  have sub:=retained_ancestor E vm iv owner here
  exact mem_filter.2 ⟨mem_range.2 i.isLt,closed _ (E.skeleton.row_mem i.isLt) _ owner.1 (sub.key_mem (request_key _))⟩

theorem current_live_iff {R:Finset Nat} (closed:E.skeleton.Closed R) {i:Fin E.dates} {c y:Nat}
    (keep:i.val∈E.skeleton.rowsOf R) (col:color (E.skeleton.forkNames R) y=c) (hit:y∈RealPath E i) :
    Live E pos R c i.val y ↔ InComponent E.word i y := by
  refine ⟨fun h=>live_touch_cell E pos h hit,?_⟩
  intro cell
  obtain ⟨u,um,own⟩:=E.skeleton.has_owner closed ⟨i.val,keep⟩ (projection_requested E pos y)
  exact ⟨(E.project_color pos R y).symm.trans col,u,um,
      E.skeleton.owned_behind um keep own ((E.project_cell pos i y).1 cell),own⟩

theorem after_own {R:Finset Nat} (closed:E.skeleton.Closed R) {s:Nat} {i:Fin E.dates} {y:Nat}
    (keep:s∈E.skeleton.rowsOf R) (si:s < i.val)
    (alive:Live E pos R (color (E.skeleton.forkNames R) (E.skeleton.row s).key) i.val y)
    (hit:y∈RealPath E i) : WholeSubtree (E.skeleton.row i.val).tree (E.skeleton.row s).tree := by
  have here:=(E.project_cell pos i y).1 (live_touch_cell E pos alive hit)
  obtain ⟨same,v,vm,iv,own⟩:=alive
  have later:=E.skeleton.atom_chain closed keep vm (si.trans_le iv)
    (same.symm.trans (E.skeleton.owned_color (E.skeleton.row_mem (mem_range.1 (mem_filter.1 vm).1)) own))
  have now:=retained_ancestor E vm iv own here
  exact (E.skeleton.after si i.isLt).2 _ (later.key_mem (request_key _)) (now.key_mem (request_key _))

theorem color_at {R:Finset Nat} {c t y:Nat} (live:Live E pos R c t y) :
    color (E.skeleton.forkNames R) y=c := (E.project_color pos R y).trans live.1

#print axioms live_touch_cell
#print axioms current_live_iff
#print axioms after_own
end
end SplayLaminar.Preorder.PartialExecution.Retained
