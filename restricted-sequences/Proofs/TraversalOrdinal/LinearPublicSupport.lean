import TraversalOrdinal.PartialGreedySupport

/-! Conversion of a uniform generalized split bound to literal geometric
Greedy searches. Query keys may be an arbitrary subset of the starting BST. -/
namespace GreedyTraversal
open BinaryTree SplayTree SplayPath DequeSplit DequeSplit.Fringe DequeHeights
open DequeGeometry DequeGeometry.GreedyStatic DequePathSearch
open DequeTraversal.DiagonalPrune.MWYZ
noncomputable section
open Classical

abbrev SplitBound (C:Nat) := ∀(T:DequeSplit.Tree)(Z:Ceilings)(xs:List Int),
  xs.length=T.size → T.ordered → T.Fresh xs → T.genCost Z xs 0≤C*T.size

/-- Every rectangle history, from any snapshot, has the same universal
bound for a preorder on any subset of the current dictionary ranks. -/
theorem any_history_of_split {C:Nat} (linear:SplitBound C) (Q:BinaryTree Nat) (bst:Q.IsBST)
    {G:History} {keys:List Int} {t c:Nat} (valid:∀x∈Q.toKeyList,x<keys.length)
    (run:HistoryRun G keys t (preorder Q) c) :
    c ≤ 19*keys.length+(2+6*C)*Q.num_nodes := by
  obtain ⟨F,sz,high,word⟩:=Cut.realize_partial_preorder Q keys.length bst valid (fun _=>0) (fun _=>false)
  have cold : Below (Int.ofNat (t+1)) (keys.map (value G t)) := by
    rintro v m
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp m
    have := latest_le G t x
    change (latest G t x : Int)<((t+1 : Nat):Int)
    omega
  have price:=partial_price F (Int.ofNat (t+1)) (keys.map (value G t)) (by simp [sz]) cold
    (C*F.high.size) (fun T Z xs eq _ dim ord fresh => by simpa only [eq] using linear T Z xs dim ord fresh)
  rw [word,sz,high,sourceSize] at price
  rw [← run.cost_eq]
  calc
    _ ≤ _ := price
    _ = _ := by ring

private theorem mapped_size {α β:Type} (Q:BinaryTree α) (f:α→β) :
    (Q.map f).num_nodes=Q.num_nodes := by
  induction Q <;> simp_all [BinaryTree.map,BinaryTree.num_nodes]

private theorem key_mem_preorder {α:Type} (Q:BinaryTree α) (x:α) : x∈preorder Q ↔ x∈Q.toKeyList := by
  induction Q with
  | nil => simp [preorder,toKeyList]
  | node k l r il ir => simp only [preorder,toKeyList,List.mem_cons,List.mem_append,il,ir]; tauto

/-- A concrete query tree on integer dictionary keys; the native history
takes its ranks in the initial ordered dictionary. -/
theorem key_history_of_split {C:Nat} (linear:SplitBound C) (Q:BinaryTree Int) (bst:Q.IsBST)
    {G:History} {keys:List Int} {t c:Nat} (ordered:keys.Pairwise (· < ·))
    (legal:∀x∈Q.toKeyList,x∈keys) (run:HistoryRun G keys t ((preorder Q).map keys.idxOf) c) :
    c ≤ 19*keys.length+(2+6*C)*Q.num_nodes := by
  let U:=Q.map keys.idxOf
  have good:=Cut.map_bst_on Q keys.idxOf bst (fun x hx y hy xy =>
    strict_word ordered (legal x hx) (legal y hy) xy)
  have bounds : ∀x∈U.toKeyList,x<keys.length := by
    intro x xm
    rw [show U=Q.map keys.idxOf from rfl,Cut.map_keyList] at xm
    obtain ⟨y,ym,rfl⟩:=List.mem_map.mp xm
    exact List.idxOf_lt_length_of_mem (legal y ym)
  have actual : HistoryRun G keys t (preorder U) c := by simpa [U,Cut.map_preorder] using run
  simpa only [U,mapped_size] using any_history_of_split linear U good bounds actual

/-- The size term charges only the union of the initial search paths.
This applies to every genuine history with the named initial BST. -/
theorem support_of_split {C:Nat} (linear:SplitBound C) (P:SearchTree) (op:P.Ordered)
    (Q:BinaryTree Int) (oq:Q.IsBST) (legal:∀x∈Q.toKeyList,x∈P.inorder)
    {G:History} {c:Nat} (past:SamePast P.height P.initialHistory G)
    (run:HistoryRun G P.inorder P.height ((preorder Q).map P.inorder.idxOf) c) :
    c ≤ 19*(P.prune (preorder Q)).inorder.length+(2+6*C)*Q.num_nodes := by
  let w:=preorder Q
  have allowed : ∀x∈w,x∈P.inorder := fun x xm=>legal x ((key_mem_preorder Q x).mp xm)
  let S:=P.prune w
  obtain ⟨_,small,b,_,sg,_,part,_,_⟩:=genuine_contraction P op w allowed
  have p:=key_history_of_split linear Q oq (P.prune_ordered op w)
    (fun x xm=>legal_pruned P op w allowed x ((key_mem_preorder Q x).mpr xm)) part
  have same:=(actual_rows_agree P op w allowed past run sg part).2
  have eq:=cost_eq_of_rows run part (by simp [w]) (fun i it=>same i (by simpa [w] using it))
  exact eq ▸ p

/-- A genuine execution exists, including from an empty tree with no requests.
The list enumerates exactly the new marked geometric points. -/
theorem witness_of_split {C:Nat} (linear:SplitBound C) (P:SearchTree) (op:P.Ordered)
    (Q:BinaryTree Int) (oq:Q.IsBST) (legal:∀x∈Q.toKeyList,x∈P.inorder) :
    ∃G c,∃ pts:List (Nat×Int),SamePast P.height P.initialHistory G ∧
      HistoryRun G P.inorder P.height ((preorder Q).map P.inorder.idxOf) c ∧
      (∀j,P.height ≤ j → j ≤ P.height+Q.num_nodes → Dictionary G j P.inorder) ∧
      pts.Nodup ∧ pts.length=c ∧
      c ≤ 19*(P.prune (preorder Q)).inorder.length+(2+6*C)*Q.num_nodes ∧
      ∀j z,(j,z)∈pts ↔ P.height≤j ∧ j<P.height+Q.num_nodes ∧ G.mark z j := by
  let U:=Q.map P.inorder.idxOf
  have good:=Cut.map_bst_on Q P.inorder.idxOf oq (fun x hx y hy xy=>
    strict_word op (legal x hx) (legal y hy) xy)
  have bounds : ∀x∈U.toKeyList,x<P.inorder.length := by
    intro x xm
    rw [show U=Q.map P.inorder.idxOf from rfl,Cut.map_keyList] at xm
    obtain ⟨y,ym,rfl⟩:=List.mem_map.mp xm
    exact List.idxOf_lt_length_of_mem (legal y ym)
  obtain ⟨G,c,pts,past,run,dictionary,nodup,card,_,marks⟩:=ordinary_partial_preorder P op U good bounds
  simp only [U,Cut.map_preorder,mapped_size] at run dictionary marks
  exact ⟨G,c,pts,past,run,dictionary,nodup,card,support_of_split linear P op Q oq legal past run,marks⟩

end
end GreedyTraversal
