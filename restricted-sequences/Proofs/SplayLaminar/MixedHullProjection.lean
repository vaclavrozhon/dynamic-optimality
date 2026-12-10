import SplayLaminar.MixedPartialExecution

/-! An unrequested gap between consecutive query keys is assigned to their
lowest common ancestor. The recursive definition also clamps both unbounded
gaps to the corresponding extreme query key. -/
namespace SplayLaminar.Mixed.HullProjection
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
attribute [local instance] Classical.propDecidable
abbrev Tree := BinaryTree Nat

def Hull (T:Tree) (y:Nat) : Prop :=
  (∃a∈T,a≤y) ∧ ∃b∈T,y≤b

def rank : Tree→Nat→Nat
  | .nil,y=>y
  | .node k l r,y=>if ∃a∈l,y≤a then rank l y else if ∃b∈r,b≤y then rank r y else k

theorem rank_mem {T:Tree} {x:Nat} (xm:x∈T) (y:Nat) : rank T y∈T := by
  induction T generalizing x with
  | nil => exact False.elim (not_mem_nil _ xm)
  | node k l r il ir =>
    rw [rank]
    split
    · rename_i found;obtain ⟨a,am,_⟩:=found;exact .left (il (x:=a) am)
    · split
      · rename_i found;obtain ⟨a,am,_⟩:=found;exact .right (ir (x:=a) am)
      · exact .here

private theorem left_cover {k y:Nat} {l r:Tree} (bst:(.node k l r : Tree).IsBST)
    (whole:Hull (.node k l r) y) (high:∃b∈l,y≤b) : Hull l y := by
  obtain ⟨b,bm,yb⟩:=high
  have small:y<k:=yb.trans_lt (lt_of_IsBST_left _ _ _ bst bm)
  obtain ⟨a,am,ay⟩:=whole.1
  refine ⟨⟨a,?_,ay⟩,⟨b,bm,yb⟩⟩
  rcases mem_node_iff.mp am with e|onL|onR
  · omega
  · exact onL
  · have := gt_of_IsBST_right _ _ _ bst onR;omega

private theorem right_cover {k y:Nat} {l r:Tree} (bst:(.node k l r : Tree).IsBST)
    (whole:Hull (.node k l r) y) (low:∃a∈r,a≤y) : Hull r y := by
  obtain ⟨a,am,ay⟩:=low
  have big:k<y:=(gt_of_IsBST_right _ _ _ bst am).trans_le ay
  obtain ⟨b,bm,yb⟩:=whole.2
  refine ⟨⟨a,am,ay⟩,⟨b,?_,yb⟩⟩
  rcases mem_node_iff.mp bm with e|onL|onR
  · omega
  · have := lt_of_IsBST_left _ _ _ bst onL;omega
  · exact onR

private theorem excluded {k y:Nat} {l r:Tree} (bst:(.node k l r : Tree).IsBST)
    (left:∃a∈l,y≤a) (right:∃b∈r,b≤y) : False := by
  obtain ⟨a,am,ya⟩:=left;obtain ⟨b,bm,byy⟩:=right
  have:=lt_of_IsBST_left _ _ _ bst am
  have:=gt_of_IsBST_right _ _ _ bst bm
  omega

theorem rank_mono {T:Tree} (bst:T.IsBST) : Monotone (rank T) := by
  induction T with
  | nil => exact fun _ _ h=>h
  | node k l r il ir =>
    intro a b ab
    by_cases bl:∃v∈l,b≤v
    · have al:∃v∈l,a≤v:=by obtain ⟨v,vm,bv⟩:=bl;exact ⟨v,vm,ab.trans bv⟩
      simpa only [rank,ite_eq_left bl,ite_eq_left al] using il (IsBST_left_of_IsBST bst) ab
    by_cases ar:∃v∈r,v≤a
    · have br:∃v∈r,v≤b:=by obtain ⟨v,vm,va⟩:=ar;exact ⟨v,vm,va.trans ab⟩
      have al:¬∃v∈l,a≤v:=fun h=>excluded bst h ar
      simpa only [rank,ite_eq_right bl,ite_eq_right al,ite_eq_left ar,ite_eq_left br] using ir (IsBST_right_of_IsBST bst) ab
    rw [rank,rank,ite_eq_right bl]
    have low : (if ∃v∈l,a≤v then rank l a else if ∃v∈r,v≤a then rank r a else k) ≤ k := by
      split
      · rename_i ex;obtain ⟨v,vm,_⟩:=ex;exact (lt_of_IsBST_left _ _ _ bst (rank_mem vm a)).le
      · exact le_rfl
    apply low.trans
    split
    · rename_i ex;obtain ⟨v,vm,_⟩:=ex;exact (gt_of_IsBST_right _ _ _ bst (rank_mem vm b)).le
    · rfl

theorem rank_fixed {T:Tree} (bst:T.IsBST) {x:Nat} (xm:x∈T) : rank T x=x := by
  induction T with
  | nil=>exact (not_mem_nil _ xm).elim
  | node k l r il ir=>
    rcases mem_node_iff.mp xm with e|onL|onR
    · subst x
      have L:¬∃v∈l,k≤v:=fun ⟨v,vm,h⟩=>(lt_of_IsBST_left _ _ _ bst vm).not_ge h
      have R:¬∃v∈r,v≤k:=fun ⟨v,vm,h⟩=>(gt_of_IsBST_right _ _ _ bst vm).not_ge h
      simp only [rank,ite_eq_right L,ite_eq_right R]
    · have L:∃v∈l,x≤v:=⟨x,onL,le_rfl⟩
      rw [rank,ite_eq_left L];exact il (IsBST_left_of_IsBST bst) onL
    · have R:∃v∈r,v≤x:=⟨x,onR,le_rfl⟩
      have L:¬∃v∈l,x≤v:=fun h=>excluded bst h R
      rw [rank,ite_eq_right L,ite_eq_left R];exact ir (IsBST_right_of_IsBST bst) onR

private theorem left_step {T l r:Tree} {k y:Nat} (sub:WholeSubtree T l)
    (bst:(.node k l r:Tree).IsBST) (w:Hull (.node k l r) y) :
    rank (.node k l r) y∈T ↔ rank l y∈T ∧ Hull l y := by
  by_cases L:∃v∈l,y≤v
  · rw [rank,ite_eq_left L];simp only [left_cover bst w L,and_true]
  rw [rank,ite_eq_right L]
  apply iff_of_false _ (fun h=>L h.2.2)
  intro m
  have lt:=lt_of_IsBST_left _ _ _ bst (sub.key_mem m)
  split at lt
  · rename_i ex;obtain ⟨v,vm,_⟩:=ex;exact (gt_of_IsBST_right _ _ _ bst (rank_mem vm y)).asymm lt
  · exact (lt_irrefl k) lt

private theorem right_step {T l r:Tree} {k y:Nat} (sub:WholeSubtree T r)
    (bst:(.node k l r:Tree).IsBST) (w:Hull (.node k l r) y) :
    rank (.node k l r) y∈T ↔ rank r y∈T ∧ Hull r y := by
  by_cases R:∃v∈r,v≤y
  · have L:¬∃v∈l,y≤v:=fun h=>excluded bst h R
    rw [rank,ite_eq_right L,ite_eq_left R];simp only [right_cover bst w R,and_true]
  rw [rank]
  apply iff_of_false _ (fun h=>R h.2.1)
  intro m
  have gt:=gt_of_IsBST_right _ _ _ bst (sub.key_mem m)
  split at gt
  · rename_i ex;obtain ⟨v,vm,_⟩:=ex;exact (lt_of_IsBST_left _ _ _ bst (rank_mem vm y)).asymm gt
  · exact (lt_irrefl k) gt

theorem rank_cell {U T:Tree} (sub:WholeSubtree U T) (bst:T.IsBST) {y:Nat} (w:Hull T y) :
    rank T y∈U ↔ Hull U y := by
  induction sub with
  | root=>exact iff_of_true (rank_mem w.1.choose_spec.1 _) w
  | left h ih=>
    rw [left_step h bst w]
    exact ⟨fun z=>(ih (IsBST_left_of_IsBST bst) z.2).1 z.1,
      fun z=>by
        have wc:Hull _ y:=⟨⟨_,h.key_mem z.1.choose_spec.1,z.1.choose_spec.2⟩,
          ⟨_,h.key_mem z.2.choose_spec.1,z.2.choose_spec.2⟩⟩
        exact ⟨(ih (IsBST_left_of_IsBST bst) wc).2 z,wc⟩⟩
  | right h ih=>
    rw [right_step h bst w]
    exact ⟨fun z=>(ih (IsBST_right_of_IsBST bst) z.2).1 z.1,
      fun z=>by
        have wc:Hull _ y:=⟨⟨_,h.key_mem z.1.choose_spec.1,z.1.choose_spec.2⟩,
          ⟨_,h.key_mem z.2.choose_spec.1,z.2.choose_spec.2⟩⟩
        exact ⟨(ih (IsBST_right_of_IsBST bst) wc).2 z,wc⟩⟩

end
end SplayLaminar.Mixed.HullProjection
