module
public import SplayTraversal.ExteriorFrames

/-! The actual unserved rank component around a query, bounded by its
two nearest prior queries. Its complement may contain unused ranks. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {m : Nat}

def InComponent (w : Fin m→Nat) (i : Fin m) (z : Nat) : Prop :=
  (∀u : Fin m,u < i → w u<w i → w u<z) ∧
  (∀u : Fin m,u < i → w i<w u → z<w u)

noncomputable def outsideKeys (t : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) : List Nat := by
  classical
  exact (((descend (splaySeq t w i.castSucc) (w i)).2.map Frame.key).filter
    (fun z=>decide (¬InComponent w i z)))

theorem outside_class {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) {i : Fin m} {z : Nat}
    (off : ¬InComponent w i z) (seen : z∈visited (splaySeq t w i.castSucc) (w i)) :
    z<floorKey w i ∨ w i<z ∧ earlier w i z := by
  classical
  by_cases lower : ∀u : Fin m,u < i → w u<w i → w u<z
  · have upper : ¬∀u : Fin m,u < i → w i<w u → z<w u := fun h=>off ⟨lower,h⟩
    push Not at upper
    obtain ⟨u,ui,hi,hz⟩:=upper
    have eq : w u=z := le_antisymm hz (le_of_not_gt (fun h=>upper_block w bst has av ui hi h seen))
    exact .inr ⟨eq ▸ hi,u,ui,eq⟩
  · push Not at lower
    obtain ⟨u,ui,lo,hz⟩:=lower
    exact .inl (lt_of_le_of_lt hz (old_below_floor av distinct ui lo))

theorem outside_row {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) (i : Fin m) :
    (outsideKeys t w i).length ≤ (spineWinners (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+
      (lowRetired (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+2 := by
  classical
  apply classified_row w bst has av i _ List.filter_sublist
  intro z zm
  obtain ⟨onFrame,off⟩:=List.mem_filter.mp zm
  apply outside_class w bst has av distinct (of_decide_eq_true off)
  rw [visited_native (seq_bst bst w _) (seq_member (has i) w _)]
  exact List.mem_append_left _ (List.mem_reverse.mpr onFrame)

theorem component_exteriors {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) :
    (∑i : Fin m,(outsideKeys t w i).length) ≤ 3*t.num_nodes+4*m :=
  aggregate_rows w bst has av distinct _ (outside_row w bst has av distinct)

#print axioms component_exteriors
end SplayTraversal.Physical
