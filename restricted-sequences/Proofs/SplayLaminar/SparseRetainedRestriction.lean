import SplayLaminar.SparseRetainedWeights
import SplayLaminar.SparseRetainedLive

/-! A passive physical rank can lie outside the requested key set of the
current subtree. Its projected owner nevertheless lies in that subtree.
All exterior requested landmarks give the same color offset on the row. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayLaminar.Preorder.Retained
noncomputable section
variable (E : PartialExecution) (pos : 0<E.dates)

theorem fix_requested {x:Nat} (mem:x∈E.input) : E.project pos x=x := by
  obtain ⟨t,valid,name⟩:=E.skeleton.query_date mem
  let i:Fin E.dates:=⟨t,valid⟩
  have eq:E.word i=x:=name
  exact eq ▸ E.project_fixed pos i

theorem projected_into {T:Tree} (sub:WholeSubtree T E.input) (i:Fin E.dates) (source:E.word i∈T)
    {y:Nat} (hit:y∈E.names i) : E.project pos y∈T := by
  have req:=(E.skeleton.subtree_row_mem sub i).2 source
  have cell:=(E.skeleton.componentHits_mem.1 (List.mem_toFinset.1 hit)).2
  exact (request_branch req).key_mem ((E.project_cell pos i y).1 cell)

include pos in
theorem row_restrict {T:Tree} (sub:WholeSubtree T E.input) (i:Fin E.dates) (source:E.word i∈T)
    (D:Finset Nat) (marks:D⊆keys E.input) :
    ((E.names i).image (color D)).card=((E.names i).image (color (D∩keys T))).card := by
  let J:=(D∪E.names i).filter (fun y=>E.project pos y∈T)
  have covers:E.names i⊆J:=fun y ym=>mem_filter.2 ⟨mem_union_right _ ym,projected_into E pos sub i source ym⟩
  have fixed (d:Nat) (dm:d∈D) : E.project pos d=d:=fix_requested E pos (keys_mem.1 (marks dm))
  have clipped:D∩J=D∩keys T:=by
    ext d
    simp only [mem_inter]
    apply and_congr_right
    intro dm
    simp only [J,mem_filter,mem_union,dm,true_or,true_and,fixed d dm,keys_mem]
  have convex:Execution.MarkConvex D J:=by
    intro x xm z zm d dm low high
    apply mem_filter.2
    refine ⟨mem_union_left _ dm,?_⟩
    have lo:=E.project_mono pos low
    have hi:=E.project_mono pos high
    rw [fixed d dm] at lo hi ⊢
    exact whole_convex E.inputBST sub (mem_filter.1 xm).2 (mem_filter.1 zm).2 (keys_mem.1 (marks dm)) lo hi
  exact clipped ▸ Execution.interval_palette_card convex covers

include pos in
theorem restricted_colors {T U:Tree} {D:Finset Nat} (sub:WholeSubtree T E.input)
    (inside:keys U⊆keys T) (marks:D⊆keys E.input) :
    sites E U D=sites E U (D∩keys T) := by
  apply sum_congr rfl
  intro i im
  exact row_restrict E pos sub i (keys_mem.1 (inside (mem_filter.1 im).2)) D marks

#print axioms row_restrict
#print axioms restricted_colors
end
end SplayLaminar.Preorder.PartialExecution.Retained
