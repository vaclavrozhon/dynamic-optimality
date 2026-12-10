import SplayLaminar.PublicPrice
import SplayTraversal.AvoidingTree

/-! The same bound directly on an ordinary query permutation, with
no input-tree witness supplied by the caller. -/
namespace SplayTraversal.Pattern
open SplayTree BinaryTree SplayPath SplayLaminar.Preorder SplayTraversal.Public
open Solution.Ackermann Finset Classical
noncomputable section
variable {α : Type} [LinearOrder α]

theorem avoids_values {n : Nat} (w : Fin n→α) (good : Physical.Avoid231 w) : Avoids (List.ofFn w) := by
  intro a b c sub ca ab
  obtain ⟨f,positions⟩:=List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 sub
  let index := fun i : Fin 3 => (⟨(f i).val,by simpa using (f i).isLt⟩ : Fin n)
  have up (i j : Fin 3) (ij : i < j) : index i < index j := f.strictMono ij
  have x : a=w (index 0) := by
    simpa [index,List.get_eq_getElem] using positions (0:Fin 3)
  have y : b=w (index 1) := by
    simpa [index,List.get_eq_getElem] using positions (1:Fin 3)
  have z : c=w (index 2) := by
    simpa [index,List.get_eq_getElem] using positions (2:Fin 3)
  exact good _ _ _ (up 0 1 (by decide)) (up 1 2 (by decide)) (x ▸ z ▸ ca) (x ▸ y ▸ ab)

theorem standard_avoids (w : List α) (good : Physical.Avoid231 w.get) : Avoids w := by
  simpa only [List.ofFn_get] using avoids_values w.get good

theorem preorder_avoids (Q : BinaryTree α) (ordered : Q.IsBST) : Avoids (preorder Q) := by
  let H:=from_trees Q Q ordered ordered rfl
  let f:=rankOf Q.toKeyList.toFinset
  obtain ⟨_,_,word,_⟩ := original_replay Q Q ordered ordered rfl
  have good:=avoids_values H.word H.avoids231
  change List.ofFn H.word=(preorder Q).map f at word
  rw [word] at good
  intro a b c sub ca ab
  have tax (x : α) (mem : x∈[a,b,c]) : x∈Q.toKeyList.toFinset :=
    List.mem_toFinset.2 ((preorder_perm Q).mem_iff.1 (sub.subset mem))
  exact good (f a) (f b) (f c) (by simpa using sub.map f)
    (rank_increasing _ (tax c (by simp)) ca) (rank_increasing _ (tax a (by simp)) ab)

theorem exists_bst_iff (w : List α) (distinct : w.Nodup) :
    (∃Q : BinaryTree α, Q.IsBST ∧ preorder Q=w) ↔ Avoids w :=
  ⟨fun ⟨Q,b,eq⟩=>eq ▸ preorder_avoids Q b,fun good=>⟨inputTree w,tree_of_avoids w distinct good⟩⟩

private theorem canonical_same (P : BinaryTree α) (w : List α) (bst : P.IsBST)
    (perm : w.Perm P.toKeyList) (avoid : Avoids w) :
    (inputTree w).IsBST ∧ P.toKeyList=(inputTree w).toKeyList ∧ preorder (inputTree w)=w := by
  have sorted:=(IsBST_iff_toKeyList_sorted P).1 bst
  obtain ⟨ordered,word⟩:=tree_of_avoids w (perm.nodup_iff.2 sorted.nodup) avoid
  refine ⟨ordered,?_,word⟩
  apply List.Perm.eq_of_pairwise (le:=fun (a b:α)=>a≤b) (fun _ _ _ _=>le_antisymm)
    (sorted.imp (fun h=>h.le)) (((IsBST_iff_toKeyList_sorted _).1 ordered).imp (fun h=>h.le))
  rw [←word] at perm
  exact perm.symm.trans (preorder_perm _)

theorem avoiding_permutation_visits : ∃B : Nat,∀{α:Type}[LinearOrder α] (P:BinaryTree α) (w:List α),
    P.IsBST → w.Perm P.toKeyList → Avoids w →
    VisitCost P w ≤ 2^(B*alpha0 (2*(forks (inputTree w)).length+1))*w.length := by
  obtain ⟨B,price⟩:=ordinary_preorder_visits
  refine ⟨B,?_⟩
  intro α inst P w bst perm avoid
  obtain ⟨ordered,same,word⟩:=canonical_same P w bst perm avoid
  simpa only [word,num_nodes_eq_length_toKeyList,←perm.length_eq] using price P _ bst ordered same

theorem avoiding_permutation_sequence_cost : ∃B : Nat,∀{α:Type}[LinearOrder α] (P:BinaryTree α) (w:List α),
    P.IsBST → w.Perm P.toKeyList → Avoids w →
    splay.sequence_cost P w.get+w.length ≤ (2^(B*alpha0 (2*(forks (inputTree w)).length+1))*w.length : Nat) := by
  obtain ⟨B,visits⟩:=avoiding_permutation_visits
  refine ⟨B,?_⟩
  intro α inst P w bst perm avoid
  have has (v : α) (vm : v∈w) : v∈P := mem_iff_mem_toKeyList.2 (perm.mem_iff.1 vm)
  have v:=visits P w bst perm avoid
  rw [visit_eq] at v
  rw [←rotation_cost_eq_sequence P w bst has]
  exact_mod_cast v

#print axioms exists_bst_iff
#print axioms avoiding_permutation_visits
#print axioms avoiding_permutation_sequence_cost
end
end SplayTraversal.Pattern
