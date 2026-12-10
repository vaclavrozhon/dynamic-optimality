import SplayLaminar.MixedExecution
import SplayLaminar.MixedCenterArms
import SplayLaminar.SparseSkeleton

/-! The original node's rank interval and its chronology component agree
even when the two input daughters are searched in independently chosen orders. -/
namespace SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder SplayTraversal.Physical SplayOrdinary SplayTree BinaryTree
noncomputable section
variable (H : SplayLaminar.Mixed.Execution)

theorem subtree_in_component (i : Fin H.dates) {y : Nat} (inside : y∈(H.row i.val).tree) :
    InComponent H.word i y := by
  have branch:=request_branch (H.row_mem i.isLt)
  have self:=request_key (H.row i.val)
  refine ⟨?_,?_⟩
  · intro u ui below
    apply lt_of_not_ge
    intro bad
    apply (H.after ui i.isLt).1
    exact whole_convex H.inputBST branch inside self (request_in (H.row_mem u.isLt)) bad below.le
  · intro u ui above
    apply lt_of_not_ge
    intro bad
    apply (H.after ui i.isLt).1
    exact whole_convex H.inputBST branch self inside (request_in (H.row_mem u.isLt)) above.le bad

theorem antichain_source {i t : Fin H.dates} (it : i<t)
    (inside : InComponent H.word i (H.word t)) : H.word t∈(H.row i.val).tree := by
  rcases ancestors_or_split (H.row_mem i.isLt) (H.row_mem t.isLt) with good|wrong|⟨v,vm,split⟩
  · exact good
  · exact ((H.after it t.isLt).1 wrong).elim
  · obtain ⟨ud,um,keyEq⟩:=H.query_date (request_in vm)
    have vu:H.row ud=v:=H.toExecution.request_unique (H.row_mem um) vm keyEq
    let u : Fin H.dates:=⟨ud,um⟩
    have treeBST : v.tree.IsBST := subtree_bst H.inputBST (request_branch vm)
    have bad (before : H.word i<v.key ∧ v.key<H.word t ∨ H.word t<v.key ∧ v.key<H.word i)
        (ances : H.word i∈v.tree) : False := by
      have ui : u < i := by
        rcases lt_trichotomy u i with earlier|eq|later
        · exact earlier
        · have names : H.word i=v.key := by rw [←eq];exact congrArg Request.key vu
          rcases before with b|b <;> omega
        · exact ((H.after later um).1 (vu ▸ ances)).elim
      have uv : H.word u=v.key := congrArg Request.key vu
      rcases before with ⟨low,high⟩|⟨low,high⟩
      · exact (inside.2 u ui (uv ▸ low)).not_gt (uv ▸ high)
      · exact (inside.1 u ui (uv ▸ high)).not_gt (uv ▸ low)
    rcases split with ⟨left,right⟩|⟨left,right⟩
    · exact (bad (.inl ⟨lt_of_IsBST_left _ _ _ treeBST left,gt_of_IsBST_right _ _ _ treeBST right⟩)
        (mem_node_iff.2 (.inr (.inl left)))).elim
    · exact (bad (.inr ⟨lt_of_IsBST_left _ _ _ treeBST left,gt_of_IsBST_right _ _ _ treeBST right⟩)
        (mem_node_iff.2 (.inr (.inr right)))).elim

theorem requested_component_iff (i : Fin H.dates) {y : Nat} (requested : y∈H.input) :
    InComponent H.word i y ↔ y∈(H.row i.val).tree := by
  refine ⟨?_,H.subtree_in_component i⟩
  intro current
  obtain ⟨d,dt,eq⟩:=H.query_date requested
  let j : Fin H.dates:=⟨d,dt⟩
  have atJ : H.word j=y := eq
  rcases lt_trichotomy i j with earlier|same|after
  · exact atJ ▸ H.antichain_source earlier (atJ ▸ current)
  · rw [←atJ,←same];exact request_key _
  · have diff : H.word j≠H.word i := fun h=>after.ne (H.word_injective h)
    rcases lt_or_gt_of_ne diff with low|high
    · exact ((current.1 j after low).ne atJ).elim
    · exact ((current.2 j after high).ne atJ.symm).elim


theorem branch_fresh_hits : Center.FreshHits H.initial H.word := by
  intro i y seen virgin
  have hit:y∈(H.atDate i.val).hits := by
    change y∈visited (H.atDate i.val).state (H.word i)
    rw [H.state_agrees i]
    exact seen
  have fresh:¬H.old i.val y := by
    rintro ⟨j,ji,key⟩
    exact virgin ⟨j,lt_trans ji i.isLt⟩ ji key
  exact H.subtree_in_component i ((H.fresh_iff i.isLt hit).1 fresh)

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.requested_component_iff
