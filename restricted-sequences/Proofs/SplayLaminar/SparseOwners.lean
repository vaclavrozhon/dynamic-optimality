import SplayLaminar.SparseGaps
import SplayTraversal.SparseDescent
import SplayLaminar.AtomInvoice

/-! Each physical key, including an unrequested key at a null link of
the input, has a unique final owner. A passive owner has an empty
daughter in the requested BST and has the same fork-gap color as its key. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

def Own (i : Fin E.dates) (y : Nat) := InComponent E.word i y ∧
  ∀t : Fin E.dates,i<t → ¬InComponent E.word t y

theorem own_exists {y : Nat} (positive : 0<E.dates) : ∃i : Fin E.dates,E.Own i y := by
  let S:=(univ : Finset (Fin E.dates)).filter (fun i=>InComponent E.word i y)
  let first : Fin E.dates:=⟨0,positive⟩
  have here : first∈S:=mem_filter.2 ⟨mem_univ _,⟨fun v hv=>False.elim (Nat.not_lt_zero v.val hv),
      fun v hv=>False.elim (Nat.not_lt_zero v.val hv)⟩⟩
  let last:=S.max' ⟨first,here⟩
  refine ⟨last,(mem_filter.1 (S.max'_mem _)).2,?_⟩
  intro t later active
  exact later.not_ge (S.le_max' _ (mem_filter.2 ⟨mem_univ _,active⟩))

theorem own_unique {i j : Fin E.dates} {y : Nat} (a : E.Own i y) (b : E.Own j y) : i=j := by
  rcases lt_trichotomy i j with earlier|same|later
  · exact (a.2 j earlier b.1).elim
  · exact same
  · exact (b.2 i later a.1).elim

theorem own_blocks {i : Fin E.dates} {y : Nat} (own : E.Own i y)
    {x : Nat} (requested : x∈E.input) (inside : InComponent E.word i x) :
    ¬SameDaughter y x (E.word i) := by
  intro same
  obtain ⟨d,dt,name⟩:=E.skeleton.query_date requested
  let j : Fin E.dates:=⟨d,dt⟩
  have wj : E.word j=x:=name
  have liveJ : InComponent E.word i (E.word j) := wj ▸ inside
  have ij : i<j := by
    rcases lt_trichotomy i j with older|eq|later
    · exact older
    · rw [←eq] at wj
      rcases same with h|h <;> omega
    · exact (prior_not_current E.skeleton.word_injective later liveJ).elim
  have mem : j∈daughterDates E.word i y:=mem_filter.2 ⟨mem_univ _,ij,wj ▸ inside,wj ▸ same⟩
  obtain ⟨t,it,live⟩:=next_daughter E.skeleton.word_injective own.1 ⟨_,mem⟩
  exact own.2 _ it live

theorem own_rejects_fork {i : Fin E.dates} {y : Nat} (own : E.Own i y) (neq : y≠E.word i)
    {R : Finset Nat} : E.word i∉E.skeleton.forkNames R := by
  intro fork
  have h:= (E.skeleton.marked_here (E.skeleton.row_mem i.isLt)).1 fork
  obtain ⟨_,⟨l,_,left⟩,r,_,right⟩:=h
  have bst:=subtree_bst E.inputBST (request_branch (E.skeleton.row_mem i.isLt))
  rcases lt_or_gt_of_ne neq with lt|gt
  · have inside : l∈(E.skeleton.row i.val).tree:=mem_node_iff.2 (.inr (.inl left))
    exact E.own_blocks own ((request_branch (E.skeleton.row_mem i.isLt)).key_mem inside)
      (E.skeleton.subtree_in_component i inside) (.inl ⟨lt,lt_of_IsBST_left _ _ _ bst left⟩)
  · have inside : r∈(E.skeleton.row i.val).tree:=mem_node_iff.2 (.inr (.inr right))
    exact E.own_blocks own ((request_branch (E.skeleton.row_mem i.isLt)).key_mem inside)
      (E.skeleton.subtree_in_component i inside) (.inr ⟨gt,gt_of_IsBST_right _ _ _ bst right⟩)

theorem own_color {i : Fin E.dates} {y : Nat} (own : E.Own i y) (R : Finset Nat) :
    color (E.skeleton.forkNames R) y=color (E.skeleton.forkNames R) (E.word i) := by
  by_cases eq : y=E.word i
  · rw [eq]
  have notFork:=E.own_rejects_fork own eq (R:=R)
  apply E.gap_constant E.skeleton.true_forks own.1 (component_self _)
  intro d dm between
  obtain ⟨global,inside⟩:=mem_filter.1 dm
  have neqD : d≠E.word i:=fun h=>notFork (h ▸ global)
  have source:=E.own_blocks own (E.skeleton.true_forks d global)
    (E.skeleton.subtree_in_component i inside)
  rcases lt_or_gt_of_ne eq with lo|hi
  · rw [min_eq_left lo.le,max_eq_right lo.le] at between
    exact source (.inl ⟨lo,lt_of_le_of_ne between.2 neqD⟩)
  · rw [min_eq_right hi.le,max_eq_left hi.le] at between
    exact source (.inr ⟨hi,lt_of_le_of_ne between.1 neqD.symm⟩)

#print axioms own_exists
#print axioms own_color
end
end SplayLaminar.Preorder.PartialExecution
