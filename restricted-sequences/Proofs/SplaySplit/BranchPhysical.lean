import SplaySplit.BranchLog

/-! Native cone properties with original global row dates. The branch
is literal and complete on its anchor; all losses and contacts retain
their actual physical meanings. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace BranchLog
variable {n : Nat} {rows : Fin n → Row} {anchor : Nat} (B : BranchLog rows anchor)

theorem source_eq {i : Fin B.length} {a : Fin n} (eq : B.date i = a) :
    B.branch.query i = (rows a).source := by
  have row := congrArg Row.source (B.row_eq i)
  rw [eq] at row
  exact row.symm

include B in
theorem sleeping {a v k : Fin n} {y z : Nat} (c : ContactLog.Contact rows a v y)
    (asub : anchor ∈ (rows a).tree) (vsub : anchor ∈ (rows v).tree)
    (ksub : anchor ∈ (rows k).tree) (ak : a < k) (kv : k < v)
    (lower : min y (rows v).source ≤ z) (upper : z ≤ max y (rows v).source) :
    z ∉ (rows k).hits := by
  obtain ⟨i, ad⟩ := B.complete a asub
  obtain ⟨j, vd⟩ := B.complete v vsub
  obtain ⟨h, kd⟩ := B.complete k ksub
  have native := B.contact c ad vd
  have ih : i < h := B.increasing.lt_iff_lt.1 (by rw [ad, kd]; exact ak)
  have hj : h < j := B.increasing.lt_iff_lt.1 (by rw [kd, vd]; exact kv)
  have no := native.sleeping_cone ih hj
    (by simpa only [B.source_eq vd] using lower) (by simpa only [B.source_eq vd] using upper)
  intro hit
  apply no
  apply (B.seen h z).2
  simpa only [kd] using hit

include B in
theorem donor_cone {a v : Fin n} {y z : Nat} (c : ContactLog.Contact rows a v y)
    (asub : anchor ∈ (rows a).tree) (vsub : anchor ∈ (rows v).tree)
    (loss : y ∈ Date.losses (descend (rows a).tree (rows a).source).2)
    (seen : z ∈ (rows a).hits) (lower : min y (rows v).source ≤ z)
    (upper : z ≤ max y (rows v).source) : z = y := by
  obtain ⟨i, ad⟩ := B.complete a asub
  obtain ⟨j, vd⟩ := B.complete v vsub
  have native := B.contact c ad vd
  have lost := (B.lost i y).2 (by simpa only [ad] using loss)
  have hit := (B.seen i z).2 (by simpa only [ad] using seen)
  exact native.donor_cone lost hit (by simpa only [B.source_eq vd] using lower)
    (by simpa only [B.source_eq vd] using upper)

end BranchLog
namespace CompletePlan

theorem global_donor_cone {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {a v : Fin plan.rows.length} {y z : Nat}
    (c : ContactLog.Contact plan.rows.get a v y)
    (loss : y ∈ Date.losses (descend (plan.rows.get a).tree (plan.rows.get a).source).2)
    (seen : z ∈ (plan.rows.get a).hits) (lower : min y (plan.rows.get v).source ≤ z)
    (upper : z ≤ max y (plan.rows.get v).source) : z = y := by
  have ay : y ∈ (plan.rows.get a).tree := visited_mem (List.mem_toFinset.1 c.first)
  have vy : y ∈ (plan.rows.get v).tree := visited_mem (List.mem_toFinset.1 c.second)
  have onInput := plan.row_key (List.get_mem _ _) ay
  obtain ⟨B⟩ := plan.branch_log bst onInput
  exact B.donor_cone c ay vy loss seen lower upper

theorem global_same_outer_side {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {a v w : Fin plan.rows.length} {y z boundary : Nat}
    (first : ContactLog.Contact plan.rows.get a v z)
    (second : ContactLog.Contact plan.rows.get a w y)
    (zl : z ∈ Date.losses (descend (plan.rows.get a).tree (plan.rows.get a).source).2)
    (yl : y ∈ Date.losses (descend (plan.rows.get a).tree (plan.rows.get a).source).2)
    (side : ((plan.rows.get v).source ≤ boundary ∧ (plan.rows.get w).source ≤ boundary ∧
        boundary ≤ z ∧ boundary ≤ y) ∨
      (z ≤ boundary ∧ y ≤ boundary ∧ boundary ≤ (plan.rows.get v).source ∧
        boundary ≤ (plan.rows.get w).source)) : z = y := by
  rcases le_total z y with zy | yz <;> rcases side with near | far
  · exact plan.global_donor_cone bst second yl first.first (by omega) (by omega)
  · exact (plan.global_donor_cone bst first zl second.first (by omega) (by omega)).symm
  · exact (plan.global_donor_cone bst first zl second.first (by omega) (by omega)).symm
  · exact plan.global_donor_cone bst second yl first.first (by omega) (by omega)

end CompletePlan
end
end SplaySplit
#print axioms SplaySplit.CompletePlan.global_donor_cone
#print axioms SplaySplit.CompletePlan.global_same_outer_side
