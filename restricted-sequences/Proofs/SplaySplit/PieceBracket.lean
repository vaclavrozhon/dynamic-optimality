import SplaySplit.BranchBracket
import SplaySplit.ConnectedRows

/-! A complete future query component supplies the exterior interval in
the native bracket. A connected upper source piece locates the actual
winning contact inside that piece, even with unrelated interleaved rows. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
noncomputable section
namespace CompletePlan

theorem before_entry_bracket {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {g d k entry : Fin plan.rows.length} {a y b : Nat} (ay : a < y) (yb : y < b)
    (left : a ∈ (plan.rows.get g).hits) (right : b ∈ (plan.rows.get d).hits)
    (late : max g d < k) (before : k < entry) (seen : y ∈ (plan.rows.get k).hits)
    (insideLeft : a ∈ (plan.rows.get entry).tree) (insideRight : b ∈ (plan.rows.get entry).tree) :
    ∃ h : Fin plan.rows.length, min g d ≤ h ∧ h ≤ max g d ∧
      y ∈ (plan.rows.get h).hits ∧
      y ∉ Date.losses (descend (plan.rows.get h).tree (plan.rows.get h).source).2 := by
  have ga : a ∈ (plan.rows.get g).tree := visited_mem (List.mem_toFinset.1 left)
  have db : b ∈ (plan.rows.get d).tree := visited_mem (List.mem_toFinset.1 right)
  have ky : y ∈ (plan.rows.get k).tree := visited_mem (List.mem_toFinset.1 seen)
  have yInput := plan.row_key (List.get_mem _ _) ky
  have ey := plan.component_convex bst entry insideLeft insideRight yInput ay.le yb.le
  have ge : g < entry := (lt_of_le_of_lt (le_max_left ..) late).trans before
  have de : d < entry := (lt_of_le_of_lt (le_max_right ..) late).trans before
  have root : (plan.rows.get entry).source ∈ (plan.rows.get entry).tree :=
    (plan.physical bst _ (List.get_mem _ _)).2
  have rootInput := plan.row_key (List.get_mem _ _) root
  have gs := plan.earlier_anchor bst ge ga insideLeft root
  have ds := plan.earlier_anchor bst de db insideRight root
  have ks := plan.earlier_anchor bst before ky ey root
  apply plan.global_bracket bst rootInput ay yb gs ds ks left right late seen
  intro j _ jk _
  by_contra! between
  have je : j < entry := jk.trans_lt before
  have sourceInput := plan.row_key (List.get_mem _ _)
    (plan.physical bst (plan.rows.get j) (List.get_mem _ _)).2
  have atEntry := plan.component_convex bst entry insideLeft insideRight sourceInput between.1 between.2
  have forbidden := (plan.after_dates bst je).1
  apply forbidden
  rw [←plan.source_at j]
  exact (plan.support_at entry _).1 atEntry

theorem bracket_in_piece {T A U : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (ambient : WholeSubtree A plan.queryTree) (top : Top U A)
    {g d k entry : Fin plan.rows.length} {a y b : Nat} (ay : a < y) (yb : y < b)
    (leftSource : (plan.rows.get g).source ∈ U) (rightSource : (plan.rows.get d).source ∈ U)
    (left : a ∈ (plan.rows.get g).hits) (right : b ∈ (plan.rows.get d).hits)
    (late : max g d < k) (before : k < entry) (seen : y ∈ (plan.rows.get k).hits)
    (insideLeft : a ∈ (plan.rows.get entry).tree) (insideRight : b ∈ (plan.rows.get entry).tree) :
    ∃ h : Fin plan.rows.length, min g d ≤ h ∧ h ≤ max g d ∧
      (plan.rows.get h).source ∈ U ∧ y ∈ (plan.rows.get h).hits ∧
        y ∉ Date.losses (descend (plan.rows.get h).tree (plan.rows.get h).source).2 := by
  obtain ⟨h, lower, upper, hit, win⟩ := plan.before_entry_bracket bst ay yb left right late before
    seen insideLeft insideRight
  have ga : a ∈ (plan.rows.get g).tree := visited_mem (List.mem_toFinset.1 left)
  have db : b ∈ (plan.rows.get d).tree := visited_mem (List.mem_toFinset.1 right)
  have ky : y ∈ (plan.rows.get k).tree := visited_mem (List.mem_toFinset.1 seen)
  have hy : y ∈ (plan.rows.get h).tree := visited_mem (List.mem_toFinset.1 hit)
  have yInput := plan.row_key (List.get_mem _ _) ky
  have ey := plan.component_convex bst entry insideLeft insideRight yInput ay.le yb.le
  have ge : g < entry := (lt_of_le_of_lt (le_max_left ..) late).trans before
  have de : d < entry := (lt_of_le_of_lt (le_max_right ..) late).trans before
  have gy := plan.earlier_anchor bst ge ga insideLeft ey
  have dy := plan.earlier_anchor bst de db insideRight ey
  refine ⟨h, lower, upper, ?_, hit, win⟩
  rcases le_total g d with gd | dg
  · have gh : g ≤ h := by simpa only [min_eq_left gd] using lower
    have hd : h ≤ d := by simpa only [max_eq_right gd] using upper
    exact plan.middle_source_in_top bst ambient top gh hd leftSource rightSource gy hy dy
  · have dh : d ≤ h := by simpa only [min_eq_right dg] using lower
    have hg : h ≤ g := by simpa only [max_eq_left dg] using upper
    exact plan.middle_source_in_top bst ambient top dh hg rightSource leftSource dy hy gy

theorem same_row_bracket {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {g k entry : Fin plan.rows.length} {a y b : Nat} (ay : a < y) (yb : y < b)
    (left : a ∈ (plan.rows.get g).hits) (right : b ∈ (plan.rows.get g).hits)
    (late : g < k) (before : k < entry) (seen : y ∈ (plan.rows.get k).hits)
    (insideLeft : a ∈ (plan.rows.get entry).tree) (insideRight : b ∈ (plan.rows.get entry).tree) :
    y ∈ (plan.rows.get g).hits ∧
      y ∉ Date.losses (descend (plan.rows.get g).tree (plan.rows.get g).source).2 := by
  obtain ⟨h, lower, upper, hit, win⟩ := plan.before_entry_bracket bst ay yb left right
    (by simpa only [max_self] using late) before seen insideLeft insideRight
  have hg : h = g := by
    simp only [min_self, max_self] at lower upper
    exact le_antisymm upper lower
  simpa only [hg] using And.intro hit win

end CompletePlan
end
end SplaySplit
#print axioms SplaySplit.CompletePlan.before_entry_bracket
#print axioms SplaySplit.CompletePlan.bracket_in_piece
#print axioms SplaySplit.CompletePlan.same_row_bracket
