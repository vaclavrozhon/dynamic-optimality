import TraversalOrdinal.PartialGreedyPublic
import Geometry.PartialGreedyRelabel
import Geometry.GreedyStaticPhysical

/-! The tree-size term of the genuine partial-preorder bound uses precisely
the initial static ancestor closure. Size and branching of the requested
preorder itself remain the original parameters. -/
namespace DequeTraversal.DiagonalPrune.MWYZ
open DequeSplit DequeSplit.Fringe DequeGeometry DequeGeometry.GreedyStatic DequePathSearch SplayTree
open SplayPath BinaryTree
noncomputable section
open Classical

def requestedKeys (T : SearchTree) (Q : BinaryTree Nat) : List Int :=
  (preorder Q).map (fun i=>(T.inorder[i]?).getD 0)

def staticSupport (T : SearchTree) (Q : BinaryTree Nat) := T.prune (requestedKeys T Q)

theorem names {x : Nat} (Q : BinaryTree Nat) : x∈preorder Q ↔ x∈Q.toKeyList := by
  induction Q with
  | nil=>simp [preorder,toKeyList]
  | node k l r il ir=>simp only [preorder,toKeyList,List.mem_cons,List.mem_append,il,ir];tauto

theorem count_map (Q : BinaryTree Nat) (f : Nat→Nat) : (Q.map f).num_nodes=Q.num_nodes :=by
  induction Q <;> simp_all [BinaryTree.map,num_nodes]

theorem forks_map (Q : BinaryTree Nat) (f : Nat→Nat) : partialForks (Q.map f)=partialForks Q :=by
  induction Q <;> simp_all [BinaryTree.map,partialForks,count_map]

theorem strict_word {ks : List Int} (ord : ks.Pairwise (·<·))
    {x y : Int} (xm : x∈ks) (ym : y∈ks) (xy : x<y) : ks.idxOf x<ks.idxOf y :=by
  have a:=List.idxOf_lt_length_of_mem xm
  have b:=List.idxOf_lt_length_of_mem ym
  by_contra! bad
  rcases bad.eq_or_lt with eq|lt
  · have xt := List.getElem_idxOf a
    have yt := List.getElem_idxOf b
    have vals:=congrArg (fun i=>ks[i]?) eq
    simp only [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,xt,yt,Option.some.injEq] at vals
    omega
  · have gt:=List.pairwise_iff_getElem.mp ord (ks.idxOf y) (ks.idxOf x) b a lt
    rw [List.getElem_idxOf b,List.getElem_idxOf a] at gt;omega

theorem every_partial_on_support (T : SearchTree) (ord : T.Ordered) (Q : BinaryTree Nat) (oq : Q.IsBST)
    (range : ∀x∈Q.toKeyList,x<T.inorder.length)
    {G : History} {c : Nat} (past : SamePast T.height T.initialHistory G)
    (run : HistoryRun G T.inorder T.height (preorder Q) c) :
    let k := (staticSupport T Q).inorder.length
    c≤19*k+2*Q.num_nodes+6*partialDiagonalPrice (partialForks Q) Q.num_nodes ∧
      ∀j,c≤19*k+2*Q.num_nodes+6*partialLevelPrice j (partialForks Q) Q.num_nodes :=by
  let key (i : Nat):=(T.inorder[i]?).getD 0
  let xs:=requestedKeys T Q
  let S:=staticSupport T Q
  let rank (i : Nat):=S.inorder.idxOf (key i)
  have keyVal (i : Nat) (m : i∈Q.toKeyList) : key i=T.inorder[i]'(range _ m):=by simp [key,List.getElem?_eq_getElem (range _ m)]
  have occurs (i : Nat) (m : i∈Q.toKeyList) : key i∈xs:=List.mem_map.mpr ⟨i,(names Q).mpr m,rfl⟩
  have present (z : Int) (zm : z∈xs) : z∈T.inorder:=by
    obtain ⟨i,im,rfl⟩:=List.mem_map.mp zm
    change key i∈T.inorder
    rw [keyVal i ((names Q).mp im)]
    exact List.getElem_mem _
  have pruned (x : Nat) (xm : x∈Q.toKeyList) : key x∈S.inorder:=
    legal_pruned T ord xs present _ (occurs x xm)
  have rs (i : Nat) (m : i∈Q.toKeyList) : rank i<S.inorder.length:=List.idxOf_lt_length_of_mem (pruned i m)
  have inc (x : Nat) (xm : x∈Q.toKeyList) (y : Nat) (ym : y∈Q.toKeyList) (xy : x<y) : rank x<rank y:=by
    apply strict_word (T.prune_ordered ord xs) (pruned x xm) (pruned y ym)
    rw [keyVal x xm,keyVal y ym]
    exact List.pairwise_iff_getElem.mp ord x y (range x xm) (range y ym) xy
  have original : xs.map T.inorder.idxOf=preorder Q:=by
    change ((preorder Q).map key).map T.inorder.idxOf=_
    rw [List.map_map]
    conv_rhs => rw [←List.map_id (preorder Q)]
    apply List.map_congr_left
    intro i im
    change T.inorder.idxOf (key i)=i
    rw [keyVal i ((names Q).mp im)]
    have nd : T.inorder.Nodup:=ord.imp Int.ne_of_lt
    exact nd.idxOf_getElem _ _
  have restricted : preorder (Q.map rank)=xs.map S.inorder.idxOf:=by
    rw [Cut.map_preorder]
    change _=((preorder Q).map key).map S.inorder.idxOf
    rw [List.map_map];rfl
  have bounds : ∀z∈(Q.map rank).toKeyList,z<S.inorder.length:=by
    intro z zm
    rw [Cut.map_keyList] at zm
    obtain ⟨i,im,rfl⟩:=List.mem_map.mp zm
    exact rs i im
  obtain ⟨G',c',_,sg,small,_,_,_,⟨dd,levels⟩,_⟩:=
    ordinary_partial_preorder S (T.prune_ordered ord xs) (Q.map rank) (Cut.map_bst_on Q rank oq inc) bounds
  rw [restricted] at small
  have srcRun : HistoryRun G T.inorder T.height (xs.map T.inorder.idxOf) c := original ▸ run
  have marks:=(actual_rows_agree T ord xs present past srcRun sg small).2
  have cc:=cost_eq_of_rows srcRun small (by simp) (fun i it=>marks i (by simpa using it))
  simpa only [←cc,forks_map,count_map] using And.intro dd levels

theorem ordinary_partial_support (T : SearchTree) (ord : T.Ordered) (Q : BinaryTree Nat) (oq : Q.IsBST)
    (range : ∀x∈Q.toKeyList,x<T.inorder.length) :
    ∃G c,∃ps : List (Nat×Int),SamePast T.height T.initialHistory G ∧
      HistoryRun G T.inorder T.height (preorder Q) c ∧
      (∀j,T.height≤j→j≤T.height+Q.num_nodes→Dictionary G j T.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧
      (c≤19*(staticSupport T Q).inorder.length+2*Q.num_nodes+6*partialDiagonalPrice (partialForks Q) Q.num_nodes ∧
        ∀j,c≤19*(staticSupport T Q).inorder.length+2*Q.num_nodes+6*partialLevelPrice j (partialForks Q) Q.num_nodes) ∧
      ∀j z,(j,z)∈ps ↔ T.height≤j ∧ j<T.height+Q.num_nodes ∧ G.mark z j :=by
  obtain ⟨G,c,ps,past,run,dict,nd,card,_,pts⟩:=ordinary_partial_preorder T ord Q oq range
  exact ⟨G,c,ps,past,run,dict,nd,card,every_partial_on_support T ord Q oq range past run,pts⟩

#print axioms every_partial_on_support
#print axioms ordinary_partial_support
end
end DequeTraversal.DiagonalPrune.MWYZ
