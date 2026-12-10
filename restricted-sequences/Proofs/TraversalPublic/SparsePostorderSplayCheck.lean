import TraversalPublic.SparsePostorderSplaySpecification
import TraversalPublic.SparseSplayCheck
import TraversalPublic.PostorderWord
import SplayTraversal.PostorderSparseLinear

namespace TraversalReview
open BinaryTree SplayTree SplayPath SplayOrdinary SplayTraversal.Public SplayTraversal.Physical
open SplayTraversal.Sparse (footprint visited_map footprint_le_visits)
open Finset
noncomputable section

private theorem sparse_postorder_map {α β : Type} (Q:BinaryTree α) (f:α→β) :
    postorder (Q.map f)=(postorder Q).map f := by
  induction Q with
  | nil=>rfl
  | node x l r il ir=>simp [postorder,BinaryTree.map,il,ir]

private theorem sparse_list_work (T : BinaryTree Nat) (u : List Nat) (tb : T.IsBST) (has : ∀x∈u,x∈T) :
    (∑i,(Mixed.path T u.get i).length)=VisitCost T u := by
  have sum:=seq_cost u.get tb (fun i=>has _ (List.get_mem ..))
  rw [←rotation_cost_eq_sequence T u tb has] at sum
  rw [visit_eq]
  exact_mod_cast sum.symm

theorem sparse_postorder_splay_traversal : SparsePostorderSplayTraversalBound := by
  obtain ⟨C,cp,bill⟩:=Postorder.sparse_rank_linear
  refine ⟨C,cp,?_⟩
  intro α inst P Q pb qb contained
  let D:=P.toKeyList.toFinset
  let f:=rankOf D
  let E:=SplayTraversal.Sparse.from_trees P Q pb qb contained
  let u:=postorder E.input
  let w:=postorder Q
  have word : u=w.map f:=sparse_postorder_map Q f
  have has (x:α) (xm:x∈w) : x∈P:=contained _ (mem_postorder.1 xm)
  have domain (x:α) (xm:x∈P) : x∈D:=List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 xm)
  have valid (y:Nat) (ym:y∈u) : y∈E.initial:=E.contains _ (mem_postorder.1 ym)
  have nd:u.Nodup:=(postorder_perm E.input).nodup_iff.2 ((IsBST_iff_toKeyList_sorted _).1 E.inputBST).nodup
  have up:=bill E.initial u.get E.initialBST (fun i=>valid _ (List.get_mem ..))
    (List.nodup_iff_injective_get.mp nd) (postorder_avoids E.input E.inputBST)
  rw [sparse_list_work _ _ E.initialBST valid,List.ofFn_get] at up
  have sub : footprint E.initial u ⊆ (footprint P w).image f := by
    intro z zm
    obtain ⟨x,xin,seen⟩:=mem_biUnion.1 zm
    have name : x∈w.map f:=word ▸ List.mem_toFinset.1 xin
    obtain ⟨a,aw,rfl⟩:=List.mem_map.1 name
    change z∈(visited (P.map f) (f a)).toFinset at seen
    rw [visited_map D P a pb domain (has a aw)] at seen
    obtain ⟨b,bm,rfl⟩:=List.mem_map.1 (List.mem_toFinset.1 seen)
    exact mem_image_of_mem f (mem_biUnion.2 ⟨a,List.mem_toFinset.2 aw,List.mem_toFinset.2 bm⟩)
  have upper:=up.trans (Nat.mul_le_mul_left C ((card_le_card sub).trans card_image_le))
  rw [word] at upper
  let tagged:=w.map (fun x=>(SplaySearch.End.left,x))
  have vals : tagged.map Prod.snd=w:=by simp [tagged]
  have mapped : (SplaySearch.Rank.word f tagged).map Prod.snd=w.map f:=by
    simp [tagged,SplaySearch.Rank.word,List.map_map,Function.comp_def]
  have score:=SplaySearch.Rank.all_visits f P.toKeyList P tagged
    (fun x xm y _ lt=>rank_increasing _ (List.mem_toFinset.2 xm) lt)
    (fun x m=>mem_iff_mem_toKeyList.1 m)
    (fun e em=>mem_iff_mem_toKeyList.1 (has _ (vals ▸ List.mem_map_of_mem (f:=Prod.snd) em)))
  rw [visits_untag,mapped,visits_untag,vals] at score
  change VisitCost (P.map f) (w.map f) ≤ C*(footprint P w).card at upper
  rw [score] at upper
  have lower:=footprint_le_visits P w pb has
  change (prunedSize P w : ℝ) ≤ splay.sequence_cost P w.get+w.length ∧
    splay.sequence_cost P w.get+w.length ≤ (C : ℝ)*prunedSize P w
  rw [pruned_size_agrees P pb,←rotation_cost_eq_sequence P w pb has,←Nat.cast_add,←visit_eq]
  exact ⟨by exact_mod_cast lower,by exact_mod_cast upper⟩

end
end TraversalReview
#print axioms TraversalReview.sparse_postorder_splay_traversal
