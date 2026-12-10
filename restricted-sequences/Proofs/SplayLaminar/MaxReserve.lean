import SplayLaminar.MaxContour
import Mathlib.Tactic

/-! The left-contour reserve acquires at most five units on an actual
maximum pivot. The physical marker certificates keep their original ranks. -/
namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.RootPreparation DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

theorem seq_bounded {N : Nat} {T : BinaryTree Nat} (bounded : ∀k∈T,k≤N)
    {n : Nat} (w : Fin n→Nat) (a : Fin (n+1)) : ∀k∈splaySeq T w a,k≤N := by
  intro k h
  rw [mem_iff_mem_toKeyList,seq_keys] at h
  exact bounded k (mem_iff_mem_toKeyList.2 h)

theorem max_reserve {n lo hi N : Nat} {T : BinaryTree Nat} (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (bounded : ∀k∈T,k≤N) (i : Fin n)
    (lower : lo≤w i) (upper : w i≤hi) (pos : 0<w i) (m : NearMatch)
    (before : m.before=clip (N-w i) (N-lo) (invT N (splaySeq T w i.castSucc)))
    (after : m.after=clip (N-w i+1) (N-lo) (invT N (splaySeq T w i.succ))) :
    leftFarReserve T w i.succ lo (w i-1) ≤ leftFarReserve T w i.castSucc lo hi+5 := by
  let x:=w i
  let u:=splaySeq T w i.castSucc
  let v:=splaySeq T w i.succ
  have boundU : ∀k∈u,k≤N:=seq_bounded bounded w _
  have boundV : ∀k∈v,k≤N:=seq_bounded bounded w _
  have xN:x≤N:=bounded x (has i)
  have loN:=lower.trans xN
  have prev:x-1≤N:=by omega
  have reflected_pre : m.before=reflect N (clip lo x u) := before.trans (clip_reflect u boundU loN xN)
  have reflected_post : m.after=reflect N (clip lo (x-1) v) := by
    have sub:N-x+1=N-(x-1):=by change 0<x at pos;omega
    change m.after=clip (N-x+1) (N-lo) (invT N v) at after
    rw [sub] at after
    exact after.trans (clip_reflect v boundV loN prev)
  let a:=renameNear (N-·) m
  have shape0 : a.before=reverseTree (clip lo x u) := by
    rw [show a=renameNear (N-·) m from rfl,renameNear_before,reflected_pre]
    exact rename_reflect N _ (clip_bounded _ boundU)
  have shape1 : a.after=reverseTree (clip lo (x-1) v) := by
    rw [show a=renameNear (N-·) m from rfl,renameNear_after,reflected_post]
    exact rename_reflect N _ (clip_bounded _ boundV)
  have order : m.before.Ordered := before ▸ clip_order _ _ _ (inv_bst (seq_bst bst _ _) boundU)
  have rb : ∀k∈m.before.inorder,k≤N := by
    rw [before]
    apply clip_bounded
    intro k km
    rw [mem_iff_mem_toKeyList,inv_keys] at km
    obtain ⟨z,_,rfl⟩:=List.mem_map.1 km
    exact Nat.sub_le ..
  let B:=unmarkedLeftFar T w i.castSucc lo x
  let A:=unmarkedLeftFar T w i.succ lo (x-1)
  let gained:=farSet a.after \ farSet a.before
  let touched:=farSet a.after ∩ (nearKeys a).toFinset
  have old_size:=near_far_growth a
  change gained.card≤1 at old_size
  have touched_size : touched.card≤2:=rename_touched order rb
  have shapeKeys : nearKeys a=hitsIn lo x u x := by
    rw [←near_spine,shape0,left_reverse,own_right _ (seq_bst bst _ _) (seq_member (has i) _ _) lower]
  have contain : A ⊆ (B∪gained)∪touched := by
    intro y ym
    obtain ⟨far,no⟩:=mem_filter.1 ym
    have atFar : y∈farSet a.after := by rw [shape1];exact far
    by_cases oldFar : y∈farSet a.before
    · by_cases met : y∈nearKeys a
      · exact mem_union_right _ (mem_inter.2 ⟨atFar,List.mem_toFinset.2 met⟩)
      · apply mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨?_,?_⟩))
        · change y∈farSet (reverseTree (clip lo x u))
          rwa [←shape0]
        · intro was
          apply no (mark_shrink_upper T w i.succ (Nat.sub_le x 1) (carry_mark w bst has was _))
          intro phys
          apply met
          rw [shapeKeys]
          have r:=clip_range lo (x-1) v y ((spine_members _).1 _ (mem_leftFarSet.1 far))
          exact List.mem_filter.2 ⟨phys,decide_eq_true ⟨r.1,r.2.trans (Nat.sub_le x 1)⟩⟩
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨atFar,oldFar⟩))
  have t1:=(card_le_card contain).trans (card_union_le ..)
  have t2:=card_union_le B gained
  have marks:A.card≤B.card+3:=by omega
  have depth:=a.depth
  rw [←length_depth,←length_depth,shape0,shape1] at depth
  have origin:=passive_upper_reserve T w i.castSucc upper lower
  change leftFarReserve T w i.succ lo (x-1)≤_+5
  apply (le_trans · (Nat.add_le_add_right origin 5))
  change 2*(SplayTraversal.Fringe.rightSpine (reverseTree (clip lo (x-1) v))).length+A.card≤
    2*(SplayTraversal.Fringe.rightSpine (reverseTree (clip lo x u))).length+B.card+5
  omega

#print axioms max_reserve
end
end SplayLaminar.Arm
