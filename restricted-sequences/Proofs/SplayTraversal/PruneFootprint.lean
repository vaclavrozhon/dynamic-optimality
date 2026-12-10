import Splay.InitialFringe
import SplayTraversal.SupportedExterior

/-! Pruning the complement of the static search footprint preserves the
entire native successful Splay computation, including each physical path
and its pairing parity. No avoidance or distinctness is needed. -/
namespace SplayTraversal.Physical
open BinaryTree SplayTree SplayOrdinary
variable {α : Type} [LinearOrder α]

private def trimmed (p : α→Bool) (f : Frame α) : Frame α := ⟨f.dir,f.key,prune p f.sibling⟩

theorem prune_visited (p : α→Bool) {t : BinaryTree α} {x : α}
    (good : ∀y∈visited t x,p y=true) : visited (prune p t) x=visited t x := by
  induction t with
  | nil => rfl
  | node k l r il ir =>
    by_cases eq : x=k
    · have keep:=good k (by simp [visited,eq])
      simp [prune,visited,eq,keep]
    · by_cases lt : x<k
      · have keep:=good k (by simp [visited,eq,lt])
        have rest:=il (fun y ym=>good y (by simp [visited,eq,lt,ym]))
        simp [prune,visited,eq,lt,keep,rest]
      · have keep:=good k (by simp [visited,eq,lt])
        have rest:=ir (fun y ym=>good y (by simp [visited,eq,lt,ym]))
        simp [prune,visited,eq,lt,keep,rest]

private theorem descend_trim (p : α→Bool) {t : BinaryTree α} {x : α}
    (bst : t.IsBST) (has : x∈t) (good : ∀y∈visited t x,p y=true) :
    descend (prune p t) x = (prune p (descend t x).1, (descend t x).2.map (trimmed p)) := by
  induction t with
  | nil => exact (not_mem_nil _ has).elim
  | node k l r il ir =>
    rcases mem_node_iff.1 has with hk|hl|hr
    · subst k
      have keep:=good x (by simp [visited])
      simp [prune,keep,descend_node_eq]
    · have lt:=lt_of_IsBST_left _ _ _ bst hl
      have keep:=good k (by simp [visited,lt,lt.ne])
      have ih:=il (IsBST_left_of_IsBST bst) hl (fun y ym=>good y (by simp [visited,lt,lt.ne,ym]))
      simp [prune,keep,descend_node_lt lt,ih,trimmed]
    · have gt:=gt_of_IsBST_right _ _ _ bst hr
      have keep:=good k (by simp [visited,gt.ne',gt.not_gt])
      have ih:=ir (IsBST_right_of_IsBST bst) hr (fun y ym=>good y (by simp [visited,gt.ne',gt.not_gt,ym]))
      simp [prune,keep,descend_node_gt gt,ih,trimmed]

omit [LinearOrder α] in
private theorem ascend_trim (p : α→Bool) (x : α) (l r : BinaryTree α) (fs : List (Frame α))
    (root : p x=true) (good : ∀f∈fs,p f.key=true) :
    prune p (splayUp (.node x l r) fs)=splayUp (.node x (prune p l) (prune p r)) (fs.map (trimmed p)) := by
  induction fs using List.twoStepInduction generalizing l r with
  | nil => simp [splayUp,prune,root]
  | singleton f =>
    rcases f with ⟨d,k,t⟩
    have pk : p k=true:=good _ List.mem_cons_self
    cases d <;> simp [splayUp,trimmed,Frame.attach,Dir.bringUp,rotateRight,rotateLeft,prune,root,pk]
  | cons_cons f g tail ih =>
    rcases f with ⟨d,k,t⟩
    rcases g with ⟨e,j,v⟩
    have pk : p k=true :=good _ List.mem_cons_self
    have pj : p j=true :=good _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have ok (a) (am : a∈tail) :=good a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ am))
    cases d <;> cases e <;>
      simp only [splayUp,List.map_cons,trimmed,Frame.attach,Dir.bringUp,reduceCtorEq,ite_true,ite_false,
        rotateRight,rotateLeft,applyChild] <;>
      rw [ih _ _ ok] <;> simp [prune,pk,pj]

theorem prune_splay (p : α→Bool) {t : BinaryTree α} {x : α} (bst : t.IsBST) (has : x∈t)
    (good : ∀y∈visited t x,p y=true) : prune p (splay t x)=splay (prune p t) x := by
  have raw:=visited_native bst has
  have root:=good x (raw ▸ List.mem_append_right _ List.mem_cons_self)
  obtain ⟨l,r,found⟩:=descend_contains' t x bst has
  have heads (f) (fm : f∈(descend t x).2): p f.key=true :=good _ (raw ▸
    List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem fm)))
  have small:=descend_trim p bst has good
  rw [found] at small
  simp only [prune,root,ite_true] at small
  generalize he : descend t x=pair at *
  rcases pair with ⟨u,fs⟩
  dsimp only at found
  subst u
  simp only [splay,he,small]
  exact ascend_trim p x l r fs root heads


variable {m : Nat} (p : α→Bool) {t : BinaryTree α} (w : Fin m→α)
    (bst : t.IsBST) (has : ∀i,w i∈t)
    (good : ∀x∈staticSupport t w,p x=true)

include bst has in
private theorem supported {i : Fin m} {x : α} (hit : x∈visited (splaySeq t w i.castSucc) (w i)) :
    x∈staticSupport t w := by
  obtain ⟨j,_,_,seen⟩:=(static_footprint w bst has 0 (Fin.last m) x).1 ⟨i,Nat.zero_le _,i.isLt,hit⟩
  exact Finset.mem_biUnion.2 ⟨j,Finset.mem_univ _,List.mem_toFinset.2 seen⟩

include bst has good

theorem prune_history (i : Fin (m+1)) : splaySeq (prune p t) w i=prune p (splaySeq t w i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [splaySeq_succ,splaySeq_succ,ih]
    exact (prune_splay p (seq_bst bst _ _) (seq_member (has i) _ _)
      (fun y ym=>good y (supported w bst has ym))).symm

theorem prune_path (i : Fin m) :
    visited (splaySeq (prune p t) w i.castSucc) (w i)=visited (splaySeq t w i.castSucc) (w i) := by
  rw [prune_history p w bst has good]
  exact prune_visited _ (fun y ym=>good y (supported w bst has ym))

theorem prune_present (i : Fin m) : w i∈prune p t := by
  have path : w i∈visited t (w i):=(visited_native bst (has i)) ▸ List.mem_append_right _ List.mem_cons_self
  have all (y) (hit : y∈visited t (w i)) :=good y (Finset.mem_biUnion.2
    ⟨i,Finset.mem_univ _,List.mem_toFinset.2 hit⟩)
  exact visited_mem ((prune_visited p all).symm ▸ path)

theorem prune_cost : splay.sequence_cost (prune p t) w = splay.sequence_cost t w := by
  have pre:=seq_cost w bst has
  have post:=seq_cost w (prune_bst p _ bst) (prune_present p w bst has good)
  simp_rw [prune_path p w bst has good] at post
  linarith

omit has good in
theorem footprint_size : (prune (fun x=>decide (x∈staticSupport t w)) t).num_nodes ≤ (staticSupport t w).card := by
  let p:=fun x=>decide (x∈staticSupport t w)
  have uniq:=((IsBST_iff_toKeyList_sorted _).1 (prune_bst p t bst)).imp (fun h=>ne_of_lt h)
  rw [num_nodes_eq_length_toKeyList,←List.toFinset_card_of_nodup uniq]
  exact Finset.card_le_card (fun x h=>of_decide_eq_true ((List.mem_filter.1
    ((prune_keys p t).subset (List.mem_toFinset.1 h))).2))

#print axioms prune_history
#print axioms prune_cost
#print axioms footprint_size
end SplayTraversal.Physical
