import Geometry.MixedDFSRelabel
import Geometry.GreedyStaticPhysical

/-! The only geometric input is a rank-word bound. Original key names
are transported by their actual index in the ordered dictionary. -/
namespace GreedyTraversal.MixedDFS
open BinaryTree SplayTree DequeSplit DequeSplit.Mixed DequeSplit.Fringe
open DequeGeometry DequeGeometry.GreedyStatic DequePathSearch
noncomputable section
open Classical

def SparseRankBound (C : Nat) := ∀ (Q : BinaryTree Nat) (dir : Nat→Bool), Q.IsBST →
  ∀ (t:Int) (hs:List Int), (∀x∈Q.toKeyList,x<hs.length) → DequeSplit.Below t hs →
    searchCost t hs (oriented Q dir) ≤ C*hs.length

/-- Transfer the grant on rank words to a literal list of geometric rows.
The original key type may have any linear order. The physical Int labels
are arbitrary ordered names with the same rank inventory. -/
theorem history_of_sparse_rank {C:Nat} (price:SparseRankBound C) {α:Type} [LinearOrder α]
    (Q:BinaryTree α) (bst:Q.IsBST) (dir:α→Bool) (ks:List α) (ord:ks.Pairwise (·<·))
    (legal:∀x∈Q.toKeyList,x∈ks) {G : History} {physical : List Int} (dim:physical.length=ks.length)
    {t c : Nat} (run:HistoryRun G physical t ((oriented Q dir).map ks.idxOf) c) :
    c≤C*ks.length := by
  let U:=Q.map ks.idxOf
  let g:=rankDirections ks dir
  have bstU:=Cut.map_bst_on Q ks.idxOf bst (fun x hx y hy xy=>index_strict ord (legal x hx) (legal y hy) xy)
  let hs:=physical.map (value G t)
  have len:hs.length=ks.length:=by simpa [hs] using dim
  have valid:∀x∈U.toKeyList,x<hs.length := by
    intro x m;rw [len]
    simp only [U,Cut.map_keyList,List.mem_map] at m
    obtain ⟨y,ym,rfl⟩:=m;exact List.idxOf_lt_length_of_mem (legal y ym)
  have old:DequeSplit.Below (Int.ofNat (t+1)) hs := by
    rintro v m
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp m
    have:=latest_le G t x
    change (latest G t x : Int)< ((t+1:Nat):Int)
    omega
  have ranked:=oriented_map Q dir g ks.idxOf (fun k m=>rankDirections_at ks dir (legal k m))
  have result:=price U g bstU (Int.ofNat (t+1)) hs valid old
  rw [len] at result
  change searchCost _ _ (oriented (Q.map ks.idxOf) g)≤_ at result
  rwa [ranked,show hs=physical.map (value G t) from rfl,run.cost_eq] at result

/-- The same bound on just the ancestor closure of the requests in the
actual prescribed initial BST, for every valid geometric history. -/
theorem footprint_of_sparse_rank {C:Nat} (price:SparseRankBound C) (P:SearchTree) (op:P.Ordered)
    (Q:BinaryTree Int) (oq:Q.IsBST) (dir:Int→Bool) (legal:∀x∈Q.toKeyList,x∈P.inorder)
    {G:History} {c:Nat} (past:SamePast P.height P.initialHistory G)
    (run:HistoryRun G P.inorder P.height ((oriented Q dir).map P.inorder.idxOf) c) :
    c≤C*(P.prune (oriented Q dir)).inorder.length := by
  let w:=oriented Q dir
  have eq (x:Int) : x∈w ↔ x∈Q.toKeyList:=oriented_mem.trans mem_iff_mem_toKeyList
  have allowed:∀x∈w,x∈P.inorder:=fun x m=>legal x ((eq x).1 m)
  obtain ⟨_,small,b,_,sg,_,part,_,_⟩:=genuine_contraction P op w allowed
  have pay:=history_of_sparse_rank price Q oq dir _ (P.prune_ordered op w)
    (fun x xm=>legal_pruned P op w allowed x ((eq x).mpr xm)) rfl part
  have same:=(actual_rows_agree P op w allowed past run sg part).2
  have h:=cost_eq_of_rows run part (by simp [w]) (fun i it=>same i (by simpa [w] using it))
  exact h ▸ pay

theorem witness_of_sparse_rank {C:Nat} (price:SparseRankBound C) (P:SearchTree) (op:P.Ordered)
    (Q:BinaryTree Int) (oq:Q.IsBST) (dir:Int→Bool) (legal:∀x∈Q.toKeyList,x∈P.inorder) :
    ∃G c,∃pts:List (Nat×Int),SamePast P.height P.initialHistory G ∧
      HistoryRun G P.inorder P.height ((oriented Q dir).map P.inorder.idxOf) c ∧
      (∀j,P.height≤j→j≤P.height+Q.num_nodes→Dictionary G j P.inorder) ∧
      pts.Nodup ∧ pts.length=c ∧ c≤C*(P.prune (oriented Q dir)).inorder.length ∧
      ∀j z,(j,z)∈pts ↔ P.height≤j ∧ j<P.height+Q.num_nodes ∧ G.mark z j := by
  let w:=(oriented Q dir).map P.inorder.idxOf
  have domain:∀i∈w,i<P.inorder.length := by
    intro i m
    obtain ⟨k,km,rfl⟩:=List.mem_map.mp m
    exact List.idxOf_lt_length_of_mem (legal k (mem_iff_mem_toKeyList.mp (oriented_mem.mp km)))
  obtain ⟨G,c,past,run,dict⟩:=realize_searches P.initialHistory P.height P.inorder
    (P.initial_dictionary op) w domain
  obtain ⟨ps,nd,len,spec⟩:=run.mark_cardinality
  exact ⟨G,c,ps,past,run,by simpa [w,oriented_length] using dict,nd,len,
    footprint_of_sparse_rank price P op Q oq dir legal past run,by simpa [w,oriented_length] using spec⟩

end
end GreedyTraversal.MixedDFS
