import SplayTraversal.DateWalk

/-! Extending the true root-to-source walk by one edge at the source
removes the otherwise possible final exit from the source's own date. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Counting

theorem native_closed_walk (h : Height) {T : BinaryTree Nat} {x : Nat} (bst : T.IsBST) (has : x∈T) :
    Walk h T (cells h T x++[(h x,false)]) := by
  induction T with
  | nil => exact (not_mem_nil _ has).elim
  | node k l r il ir =>
    rcases mem_node_iff.1 has with rfl|left|right
    · simpa [cells,descend_node_eq] using
        (Walk.left (k:=x) (r:=r) (h:=h) (Walk.stop (h:=h) l))
    · have low:=lt_of_IsBST_left _ _ _ bst left
      simpa [cells,descend_node_lt low] using
        (Walk.left (k:=k) (r:=r) (il (IsBST_left_of_IsBST bst) left))
    · have high:=gt_of_IsBST_right _ _ _ bst right
      simpa [cells,descend_node_gt high] using
        (Walk.right (k:=k) (l:=l) (ir (IsBST_right_of_IsBST bst) right))

private theorem without_last {w : List Bool} {z : Bool} (shape : Armored (w++[z])) :
    ∃(a d b : Bool) (k : Nat) (pre post : List Bool),[a]++List.replicate k d++[b]=pre++w++post := by
  obtain ⟨a,d,b,c,k,pre,post,e⟩:=shape
  have longer : (pre++w).length≤([a]++List.replicate k d++[b]).length := by
    have size:=congrArg List.length e
    simp at size ⊢
    omega
  have pref : pre++w <+: [a]++List.replicate k d++[b] := by
    have first : pre++w <+: [a]++List.replicate k d++[b,c] :=
      ⟨z::post,by simpa [List.append_assoc] using e.symm⟩
    have second : [a]++List.replicate k d++[b] <+: [a]++List.replicate k d++[b,c] :=
      ⟨[c],by simp [List.append_assoc]⟩
    exact List.prefix_of_prefix_length_le first second longer
  obtain ⟨tail,eq⟩:=pref
  exact ⟨a,d,b,k,pre,tail,eq.symm⟩

theorem terminal_word {h : Height} {T : BinaryTree Nat} {x : Nat}
    (bst : T.IsBST) (has : x∈T) (ok : Valid h T) (pre tail : List Cell)
    (split : cells h T x=pre++tail) (same : ∀a∈tail,a.1=h x) :
    ∃(a d b : Bool) (k : Nat) (p s : List Bool),
      [a]++List.replicate k d++[b]=p++tail.map Prod.snd++s := by
  have walk:=native_closed_walk h bst has
  have sh:=walk_plateaus ok walk pre (tail++[(h x,false)]) [] (h x)
    (by simp [split,List.append_assoc]) (by
      intro c cm
      rcases List.mem_append.1 cm with m|m
      · exact same c m
      · exact congrArg Prod.fst (List.mem_singleton.1 m))
  apply without_last (z:=false)
  simpa using sh

#print axioms terminal_word
end SplayTraversal.Physical.Date
