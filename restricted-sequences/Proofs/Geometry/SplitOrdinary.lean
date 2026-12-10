import Geometry.PreorderRow
import Geometry.PathRealize

/-! The preferred-path bound applied to the genuine ordinary algorithm,
including all searched keys permanently present in its original dictionary. -/
namespace DequeSplit
open DequeGeometry DequeHeights DequePathSearch

theorem preorder_sandwich (T : Tree) (t : Int) (xs : List Int) (n : xs.length=T.size) (old : Below t xs) :
    (T.label t).cost xs≤searchCost t xs (T.preorder 0) ∧
      searchCost t xs (T.preorder 0)≤(T.label t).cost xs+3*T.size := by
  obtain ⟨P,R,h⟩ := preorder_return T t [] xs [] n (by simpa [dict] using old) trivial
  have a := h.included
  have b := h.charged
  simp only [dict,List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,DequeBlocks.left_nil,Nat.add_zero] at a b
  omega

theorem preferred_preorder (T : Tree) (t : Int) (xs : List Int) (n : xs.length=T.size) (old : Below t xs) :
    searchCost t xs (T.preorder 0)≤coefficient*(T.size+T.lightMass)+3*T.size := by
  have split := preferred_bound (T.label t) xs (by simpa using n) (T.label_ordered t) (T.label_fresh t xs old)
  have costs := (preorder_sandwich T t xs n old).2
  simp only [Tree.label_lightMass,Tree.label_size] at split
  omega

theorem strahler_preorder (T : Tree) (t : Int) (xs : List Int) (n : xs.length=T.size) (old : Below t xs) :
    searchCost t xs (T.preorder 0)≤coefficient*(T.size*T.strahler)+3*T.size := by
  have split := (T.label t).strahler_cost xs (by simpa using n) (T.label_ordered t) (T.label_fresh t xs old)
  have costs := (preorder_sandwich T t xs n old).2
  simp only [Tree.label_rank,Tree.label_size] at split
  omega

theorem historical_strahler {H : History} {keys : List Int} {n c : Nat} (T : Tree)
    (len : keys.length=T.size) (run : HistoryRun H keys n (T.preorder 0) c) :
    c≤coefficient*(T.size*T.strahler)+3*T.size := by
  have old : Below (Int.ofNat (n+1)) (keys.map (value H n)) := by
    rintro v m; obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    have := latest_le H n x
    change (latest H n x : Int) < ((n+1 : Nat):Int); omega
  have h := strahler_preorder T _ _ (by simpa using len) old
  rwa [run.cost_eq] at h

/-- Given the input search tree and the unrelated initial physical BST,
construct the full actual Greedy geometric output and bound its cardinality. -/
theorem preorder_from_tree (start : SearchTree) (ord : start.Ordered) (T : Tree)
    (len : start.inorder.length=T.size) :
    ∃G c,∃ps : List (Nat×Int), SamePast start.height start.initialHistory G ∧
      HistoryRun G start.inorder start.height (T.preorder 0) c ∧
      (∀j,start.height≤j→j≤start.height+T.size→Dictionary G j start.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧ c≤coefficient*(T.size*T.strahler)+3*T.size ∧
      ∀j z,(j,z)∈ps ↔ start.height≤j ∧ j<start.height+T.size ∧ G.mark z j := by
  have valid : ∀i∈T.preorder 0,i<start.inorder.length := by
    intro i m; simpa [len] using (T.preorder_range 0 i m).2
  obtain ⟨G,c,past,run,ds⟩ := realize_searches start.initialHistory start.height start.inorder
    (start.initial_dictionary ord) (T.preorder 0) valid
  obtain ⟨ps,nd,fee,pts⟩ := run.mark_cardinality
  exact ⟨G,c,ps,past,run,by simpa using ds,nd,fee,historical_strahler T len run,by simpa using pts⟩

end DequeSplit
