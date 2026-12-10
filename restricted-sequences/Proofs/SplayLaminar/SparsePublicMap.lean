import SplayLaminar.SparseTraversal
import SplayLaminar.PublicTraversal
import Splay.PublicPathCost

/-! Order-uniform sparse preorders, preserving the exact original
static path footprint under one fixed dictionary ranking. -/
namespace SplayTraversal.Sparse
open SplayTraversal.Public SplayTraversal.Physical SplayTree BinaryTree SplayPath
open SplayLaminar.Preorder Finset Classical
noncomputable section
variable {α : Type} [LinearOrder α]

def footprint (P : BinaryTree α) (w : List α) : Finset α :=
  w.toFinset.biUnion (fun x=>(visited P x).toFinset)

private theorem ordered_map (Q : BinaryTree α) (D : Finset α) (bst : Q.IsBST)
    (subset : ∀x∈Q.toKeyList,x∈D) : (Q.map (rankOf D)).IsBST := by
  rw [IsBST_iff_toKeyList_sorted,SplaySearch.Rank.map_keys,List.pairwise_map]
  exact ((IsBST_iff_toKeyList_sorted _).1 bst).imp_of_mem fun xm _ lt=>rank_increasing D (subset _ xm) lt

theorem visited_map (D : Finset α) (P : BinaryTree α) (x : α) (bst : P.IsBST)
    (within : ∀z∈P,z∈D) (here : x∈P) :
    visited (P.map (rankOf D)) (rankOf D x)=(visited P x).map (rankOf D) := by
  induction P with
  | nil => exact (not_mem_nil _ here).elim
  | node k l r il ir =>
    rcases mem_node_iff.1 here with eq|left|right
    · subst x;simp [BinaryTree.map,visited]
    · have lt:=lt_of_IsBST_left _ _ _ bst left
      have less:=rank_increasing D (within _ (.left left)) lt
      simp only [BinaryTree.map,visited,less.ne,lt.ne,less,lt,↓reduceIte,List.map_cons]
      exact congrArg _ (il (IsBST_left_of_IsBST bst) (fun z h=>within z (.left h)) left)
    · have gt:=gt_of_IsBST_right _ _ _ bst right
      have more:=rank_increasing D (within _ .here) gt
      simp only [BinaryTree.map,visited,more.ne.symm,gt.ne.symm,more.not_gt,gt.not_gt,↓reduceIte,List.map_cons]
      exact congrArg _ (ir (IsBST_right_of_IsBST bst) (fun z h=>within z (.right h)) right)

def from_trees (P Q : BinaryTree α) (pb : P.IsBST) (qb : Q.IsBST)
    (contains : ∀x∈Q,x∈P) : PartialExecution where
  input:=Q.map (rankOf P.toKeyList.toFinset)
  initial:=P.map (rankOf P.toKeyList.toFinset)
  inputBST:=ordered_map Q _ qb (fun x xm=>List.mem_toFinset.2 (mem_iff_mem_toKeyList.1
    (contains x (mem_iff_mem_toKeyList.2 xm))))
  initialBST:=ordered_map P _ pb (fun _ xm=>List.mem_toFinset.2 xm)
  contains:=by
    intro z zm
    rw [mem_iff_mem_toKeyList,SplaySearch.Rank.map_keys] at zm ⊢
    obtain ⟨x,xm,rfl⟩:=List.mem_map.1 zm
    exact List.mem_map.2 ⟨x,mem_iff_mem_toKeyList.1 (contains _ (mem_iff_mem_toKeyList.2 xm)),rfl⟩

private theorem reindex {s t : Nat} (P : BinaryTree α) (a : Fin s→α) (b : Fin t→α)
    (eq : s=t) (names : ∀i,a i=b (i.cast eq)) :
    splay.sequence_cost P a=splay.sequence_cost P b := by
  subst t
  have same : a=b:=funext (fun i=>names i)
  rw [same]

theorem native_list (E : PartialExecution) : VisitCost E.initial (List.ofFn E.word)=E.visits := by
  let w:=List.ofFn E.word
  have size : w.length=E.dates:=List.length_ofFn
  have has (x : Nat) (xm : x∈w) : x∈E.initial:=by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.1 xm
    exact E.present i
  have same:=reindex E.initial w.get E.word size (fun i=>by simp [w];rfl)
  have orig:=rotation_cost_eq_sequence E.initial w E.initialBST has
  have result:=E.native_cost
  rw [←same,←orig,←size] at result
  rw [visit_eq]
  exact_mod_cast result

theorem original (P Q : BinaryTree α) (pb : P.IsBST) (qb : Q.IsBST) (has : ∀x∈Q,x∈P) :
    let E:=from_trees P Q pb qb has
    E.dates=Q.num_nodes ∧ E.support.card≤(footprint P (preorder Q)).card ∧
      VisitCost P (preorder Q)=E.visits := by
  let E:=from_trees P Q pb qb has
  let D:=P.toKeyList.toFinset
  let f:=rankOf D
  let seq:=preorder Q
  change E.dates=Q.num_nodes ∧ E.support.card≤(footprint P seq).card ∧ VisitCost P seq=E.visits
  have idx : E.dates=Q.num_nodes:=by
    rw [show E.dates=E.skeleton.input.num_nodes from dates_eq E.skeleton]
    change (Q.map f).num_nodes=Q.num_nodes
    rw [num_nodes_eq_length_toKeyList,num_nodes_eq_length_toKeyList,SplaySearch.Rank.map_keys,List.length_map]
  have word : List.ofFn E.word=seq.map f :=
    (true_word E.skeleton).trans (mapped_preorder f Q)
  have hasKey (x : α) (m : x∈seq) : x∈P :=
    has x (mem_iff_mem_toKeyList.2 ((preorder_perm Q).mem_iff.1 m))
  have base (x : α) (m : x∈P) : x∈D:=List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 m)
  have sub : E.support⊆(footprint P seq).image f:=by
    intro z zm
    obtain ⟨i,_,hit⟩:=mem_biUnion.1 zm
    have iMem : E.word i∈seq.map f := word ▸ List.mem_ofFn.2 ⟨i,rfl⟩
    obtain ⟨x,xin,eq⟩:=List.mem_map.1 iMem
    change z∈(visited (P.map f) (E.word i)).toFinset at hit
    rw [←eq,visited_map D P x pb base (hasKey x xin)] at hit
    obtain ⟨y,ym,rfl⟩:=List.mem_map.1 (List.mem_toFinset.1 hit)
    exact mem_image_of_mem f (mem_biUnion.2 ⟨x,List.mem_toFinset.2 xin,List.mem_toFinset.2 ym⟩)
  refine ⟨idx,(card_le_card sub).trans card_image_le,?_⟩
  rw [←native_list E,word]
  let tagged:=seq.map (fun x=>(SplaySearch.End.left,x))
  have vals : tagged.map Prod.snd=seq:=by simp [tagged]
  have mapped : (SplaySearch.Rank.word f tagged).map Prod.snd=seq.map f :=by
    simp [tagged,SplaySearch.Rank.word,List.map_map,Function.comp_def]
  have score:=SplaySearch.Rank.all_visits f P.toKeyList P tagged
    (fun x xm y _ lt=>rank_increasing _ (List.mem_toFinset.2 xm) lt) (fun x m=>mem_iff_mem_toKeyList.1 m)
    (fun e em=>mem_iff_mem_toKeyList.1 (hasKey _ (vals ▸ List.mem_map_of_mem (f:=Prod.snd) em)))
  rw [visits_untag,mapped,visits_untag,vals] at score
  exact score.symm

#print axioms original
end
end SplayTraversal.Sparse
