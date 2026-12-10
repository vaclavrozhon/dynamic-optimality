import TraversalPublic.PostorderWord
import SplayTraversal.PostorderBatches
import SplayLaminar.TraversalLinearBridge

/-! Normalize the actual keys of both original trees into one consecutive
dictionary. The resulting chronological word is a permutation of that
dictionary, and the physical path cost is invariant under the normalization. -/
namespace TraversalReview
open BinaryTree SplayTree SplayPath SplayOrdinary SplayTraversal.Public SplayTraversal.Physical Finset
noncomputable section

private theorem map_postorder {α β : Type} (Q : BinaryTree α) (r : α→β) :
    postorder (Q.map r)=(postorder Q).map r := by
  induction Q with
  | nil => rfl
  | node x l u il iu => simp [BinaryTree.map,postorder,il,iu]

private theorem rank_lt_size {α : Type} [LinearOrder α] (D : Finset α) {x : α} (xm:x∈D) :
    rankOf D x < D.card := by
  change (D.filter (·<x)).card < D.card
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.2 ⟨filter_subset .., fun eq => by
    have inside : x∈D.filter (·<x) := eq.symm ▸ xm
    exact (lt_irrefl x) (mem_filter.1 inside).2⟩

private theorem list_visits (T : BinaryTree Nat) (u : List Nat) (tb : T.IsBST) (has : ∀x∈u,x∈T) :
    (∑i,(Mixed.path T u.get i).length)=VisitCost T u := by
  have sum := seq_cost u.get tb (fun i=>has _ (List.get_mem ..))
  rw [←rotation_cost_eq_sequence T u tb has] at sum
  rw [visit_eq]
  exact_mod_cast sum.symm

def PostorderRankPrice (C : Nat) : Prop :=
  ∀ {n : Nat} (T : BinaryTree Nat) (w : Fin n→Nat),
    T.IsBST → (∀i,w i∈T) → (∀y∈T,y < n) → Postorder.Schedule w →
    (∑i,(Mixed.path T w i).length) ≤ C*n

theorem postorder_splay_from_native {C : Nat} (positive : 0 < C) (bill : PostorderRankPrice C) :
    PostorderSplayTraversalBound := by
  refine ⟨C,positive,?_⟩
  intro α inst P Q pb qb same
  have sorted : P.toKeyList=Q.toKeyList :=
    ((IsBST_iff_toKeyList_sorted P).mp pb).eq_of_mem_iff ((IsBST_iff_toKeyList_sorted Q).mp qb)
      (fun x=>by simpa only [←mem_iff_mem_toKeyList] using same x)
  let D:=P.toKeyList.toFinset
  let r:=rankOf D
  let H:=SplayTraversal.Public.from_trees P Q pb qb sorted
  let u:=postorder H.input
  let v:=postorder Q
  have words : u=v.map r := map_postorder Q r
  have size : u.length=P.num_nodes := by
    rw [words,List.length_map,num_nodes_eq_length_toKeyList,sorted]
    exact (postorder_perm Q).length_eq
  have dn : D.card=u.length := by
    rw [size,num_nodes_eq_length_toKeyList]
    exact List.toFinset_card_of_nodup ((IsBST_iff_toKeyList_sorted P).1 pb).nodup
  have all (y : Nat) (m:y∈H.initial) : y < u.length := by
    change y∈P.map r at m
    rw [mem_iff_mem_toKeyList,SplaySearch.Rank.map_keys] at m
    obtain ⟨x,xm,rfl⟩:=List.mem_map.1 m
    exact dn ▸ rank_lt_size D (List.mem_toFinset.2 xm)
  have member (y : Nat) (m:y∈u) : y∈H.initial := (H.same _).2 (mem_postorder.mp m)
  have valid (i : Fin u.length) : u.get i < u.length := all _ (member _ (List.get_mem ..))
  have nodup : u.Nodup := (postorder_perm H.input).nodup_iff.2
    ((IsBST_iff_toKeyList_sorted _).mp H.inputBST).nodup
  have inj : Function.Injective u.get := List.nodup_iff_injective_get.mp nodup
  let f : Fin u.length → Fin u.length := fun i=>⟨u.get i,valid i⟩
  have onto : Function.Surjective f := Finite.injective_iff_surjective.mp
    (fun i j eq=>inj (congrArg Fin.val eq))
  have schedule : Postorder.Schedule u.get :=
    ⟨valid,fun y h=>by obtain ⟨i,eq⟩:=onto ⟨y,h⟩;exact ⟨i,congrArg Fin.val eq⟩,
      inj,postorder_avoids H.input H.inputBST⟩
  have cap := bill H.initial u.get H.initialBST (fun i=>member _ (List.get_mem ..)) all schedule
  rw [list_visits _ _ H.initialBST member,size,words] at cap
  have inP (z : α) (zm:z∈v) : z∈P := (same _).2 (mem_postorder.mp zm)
  let tagged:=v.map (fun x=>(SplaySearch.End.left,x))
  have vals : tagged.map Prod.snd=v:=by simp [tagged]
  have mapped : (SplaySearch.Rank.word r tagged).map Prod.snd=v.map r :=by
    simp [tagged,SplaySearch.Rank.word,List.map_map,Function.comp_def]
  have score:=SplaySearch.Rank.all_visits r P.toKeyList P tagged
    (fun x xm y _ lt=>rank_increasing _ (List.mem_toFinset.2 xm) lt)
    (fun x m=>mem_iff_mem_toKeyList.1 m)
    (fun e em=>mem_iff_mem_toKeyList.1 (inP _ (vals ▸ List.mem_map_of_mem (f:=Prod.snd) em)))
  rw [visits_untag,mapped,visits_untag,vals] at score
  change VisitCost (P.map r) (v.map r) ≤ C*P.num_nodes at cap
  rw [score] at cap
  have length : v.length=P.num_nodes := by simpa [words] using size
  have lower : P.num_nodes ≤ VisitCost P v := by rw [visit_eq,←length];omega
  change (P.num_nodes : ℝ) ≤ splay.sequence_cost P v.get+v.length ∧
    splay.sequence_cost P v.get+v.length ≤ (C : ℝ)*P.num_nodes
  rw [←rotation_cost_eq_sequence P v pb inP,←Nat.cast_add,←visit_eq]
  exact ⟨by exact_mod_cast lower,by exact_mod_cast cap⟩

end
end TraversalReview
#print axioms TraversalReview.postorder_splay_from_native
