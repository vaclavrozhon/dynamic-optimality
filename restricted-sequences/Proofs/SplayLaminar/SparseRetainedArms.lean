import SplayLaminar.SparseRetainedPackets
import SplayLaminar.SparseRetainedPrices

/-! Both proper phases pay for the exact retained contacts of actual rows
on the original sparse dictionary with the same native rates. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (E:PartialExecution)

theorem mask_right_colors_at_rate (pos:0<E.dates) {R:Finset Nat} (closed:E.skeleton.Closed R)
    (kept:(E.skeleton.rowsOf R).Nonempty) {c l h s:Nat} {u:Fin E.dates} (span:Retained.Span E R c l h)
    (witness:Retained.RightWitness E pos R c u) (start:s∈E.skeleton.atomOwners R c)
    (a b:Fin (E.dates+1)) (ab:a≤b) (sa:s≤a.val) (bu:b.val≤u.val+1)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin E.dates)) (AW:during a b⊆W) (marked:E.maskSingle R W f)
    (rates:Execution.ColorRates) : rates.den*(∑i∈during a b,E.maskSites R c f i)≤rates.factor*E.maskBudget R c f W rates := by
  obtain ⟨P,names,own⟩:=Retained.right_packet E pos closed kept span witness start a b ab sa bu
  have raw:=E.mask_min_price span P (E.skeleton.base_le_cut ..) le_rfl f mono W AW marked
    (fun i im lo hi=>(mem_filter.1 ((own i im).2 ⟨lo,hi⟩)).1) (fun i im y ym=>(names i im y).1 ym) rates
  rwa [sum_congr rfl (fun i im=>E.mask_color_eq f i (names i im))] at raw

theorem mask_left_colors_at_rate (pos:0<E.dates) {R:Finset Nat} (closed:E.skeleton.Closed R)
    (kept:(E.skeleton.rowsOf R).Nonempty) {c l h s:Nat} {u:Fin E.dates} (span:Retained.Span E R c l h)
    (witness:Retained.LeftWitness E pos R c u) (start:s∈E.skeleton.atomOwners R c)
    (a b:Fin (E.dates+1)) (ab:a≤b) (sa:s≤a.val) (bu:b.val≤u.val+1)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin E.dates)) (AW:during a b⊆W) (marked:E.maskSingle R W f)
    (rates:Execution.ColorRates) : rates.den*(∑i∈during a b,E.maskSites R c f i)≤rates.factor*E.maskBudget R c f W rates := by
  obtain ⟨valid,quiet,stable,moves,names,own⟩:=Retained.left_packet E pos closed kept span witness start a b ab sa bu
  have raw:=E.mask_max_price span (top:=fun t=>E.skeleton.fallingCut R c h t.val) ab le_rfl span.1
    (fun i=>E.skeleton.cut_le_high ..) valid quiet stable moves f mono W AW marked
    (fun i im lo hi=>(mem_filter.1 ((own i im).2 ⟨lo,hi⟩)).1) (fun i im y ym=>(names i im y).1 ym) rates
  rwa [sum_congr rfl (fun i im=>E.mask_color_eq f i (names i im))] at raw

#print axioms mask_right_colors_at_rate
#print axioms mask_left_colors_at_rate
end
end SplayLaminar.Preorder.PartialExecution
