import SplayLaminar.CappedFar
import SplayLaminar.OwnReserve

namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.RootPreparation DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

def reserve (f : Nat → Nat) (C : Finset Nat) (K : Nat) {m : Nat} (T : BinaryTree Nat)
    (w : Fin m → Nat) (t : Fin (m+1)) (lo hi : Nat) : Nat :=
  2*mass f C K (farSet (clip lo hi (splaySeq T w t))) + mass f C K (unmarkedFar T w t lo hi)

theorem reserve_start (f : Nat → Nat) (C : Finset Nat) (K : Nat) {m : Nat} (T : BinaryTree Nat)
    (w : Fin m → Nat) (t : Fin (m+1)) (lo hi : Nat) :
    reserve f C K T w t lo hi ≤ 3*(C.card*K) := by
  unfold reserve
  have h := start f C K (farSet (clip lo hi (splaySeq T w t)))
  have u := start f C K (unmarkedFar T w t lo hi)
  omega

theorem passive (f : Nat → Nat) (C : Finset Nat) (K : Nat) {m l u r : Nat}
    (T : BinaryTree Nat) (w : Fin m → Nat) (t : Fin (m+1)) (lu : l≤u) :
    reserve f C K T w t u r ≤ reserve f C K T w t l r := by
  have less := passive_contour (splaySeq T w t) (r:=r) lu
  have fs : farSet (clip u r (splaySeq T w t)) ⊆ farSet (clip l r (splaySeq T w t)) := by
    intro x hx
    exact List.mem_toFinset.mpr (less.subset (List.mem_toFinset.mp hx))
  have us : unmarkedFar T w t u r ⊆ unmarkedFar T w t l r := by
    intro y ym
    obtain ⟨cont,no⟩ := mem_filter.mp ym
    exact mem_filter.mpr ⟨fs cont,fun yes => no (mark_weaken T w t lu yes)⟩
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (weak fs)) (weak us)

theorem own (f : Nat → Nat) (C : Finset Nat) (K : Nat) {n lo hi : Nat}
    {T : BinaryTree Nat} (w : Fin n → Nat) (bst : T.IsBST) (has : ∀i,w i∈T)
    (i : Fin n) (lower : lo≤w i) (upper : w i≤hi) (m : NearMatch)
    (before : m.before=clip (w i) hi (splaySeq T w i.castSucc))
    (after : m.after=clip (w i+1) hi (splaySeq T w i.succ)) :
    reserve f C K T w i.succ (w i+1) hi ≤ reserve f C K T w i.castSucc lo hi + 5 := by
  let x := w i
  let b := unmarkedFar T w i.castSucc x hi
  let a := unmarkedFar T w i.succ (x+1) hi
  let gained := farSet m.after \ farSet m.before
  let touched := farSet m.after ∩ (nearKeys m).toFinset
  have ord : m.before.Ordered := before ▸ clip_order _ _ _ (seq_bst bst _ _)
  have cap : gained.card≤1 := near_far_growth m
  have contacts : touched.card≤2 := near_after_touched m ord
  have contained : a⊆(b∪gained)∪touched := by
    intro y ym
    obtain ⟨far,no⟩ := mem_filter.1 ym
    have atFar : y∈farSet m.after := after ▸ far
    by_cases oldFar : y∈farSet m.before
    · by_cases seen : y∈nearKeys m
      · exact mem_union_right _ (mem_inter.2 ⟨atFar,List.mem_toFinset.2 seen⟩)
      · refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨before ▸ oldFar,?_⟩))
        intro marked
        apply no (mark_weaken T w i.succ (Nat.le_succ x) (carry_mark w bst has marked _))
        intro physical
        apply seen
        have range := clip_range (x+1) hi _ y ((spine_members _).2 _ (List.mem_toFinset.1 far))
        have bounds : x≤y ∧ y≤hi := ⟨(Nat.le_succ _).trans range.1,range.2⟩
        rw [←near_spine,before,←own_left _ (seq_bst bst _ _) (seq_member (has i) _ _) upper]
        exact List.mem_filter.2 ⟨physical,by simpa [inRange] using bounds⟩
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨atFar,oldFar⟩))
  have extra : a ⊆ b ∪ (gained ∪ touched) := by
    rw [← union_assoc]; exact contained
  have us := insert_charge (f:=f) (C:=C) (K:=K) extra
  have add := card_union_le gained touched
  have sp : farSet m.after ⊆ farSet m.before ∪ gained := by
    intro y hy
    by_cases yo : y ∈ farSet m.before
    · exact mem_union_left _ yo
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,yo⟩)
  have fs := insert_charge (f:=f) (C:=C) (K:=K) sp
  have init := passive f C K T w i.castSucc (r:=hi) lower
  unfold reserve at init ⊢
  rw [← after]
  rw [← before] at init
  change mass f C K (unmarkedFar T w i.succ (x+1) hi) ≤
    mass f C K (unmarkedFar T w i.castSucc x hi) + (gained ∪ touched).card at us
  dsimp only [x] at us
  omega

theorem bad_after {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (bounds : lo≤hi) (i : Fin m) (out : hi<w i) :
    unmarkedFar T w i.succ lo hi ⊆
      (unmarkedFar T w i.castSucc lo hi \ (rowHits T w i lo hi).toFinset) ∪ endpointSet (rowHits T w i lo hi) := by
  let xs := rowHits T w i lo hi
  let b0 := unmarkedFar T w i.castSucc lo hi
  let b1 := unmarkedFar T w i.succ lo hi
  let pre := splaySeq T w i.castSucc
  obtain ⟨mch,before,after,_,_⟩ := genuine_tape_right pre (seq_bst bst _ _) (seq_member (has i) _ _) out bounds
  have subset : b1⊆(b0\xs.toFinset)∪endpointSet xs := by
    intro y post
    obtain ⟨onSpine,no⟩ := mem_filter.1 post
    have atFar : y∈farSet (clip lo hi (splay pre (w i))) := by
      change y∈farSet (clip lo hi (splaySeq T w i.succ)) at onSpine
      rwa [splaySeq_succ] at onSpine
    have surf : OnSurface y (clip lo hi (splay pre (w i))) := .inl (List.mem_toFinset.1 atFar)
    by_cases seen : y∈xs
    · exact mem_union_right _ (mem_filter.2 ⟨List.mem_toFinset.2 seen,
        unmarked_survivor (seq_bst bst _ _) (seq_member (has i) _ _) (.inr out) bounds seen surf
          (fun mark=>no (now_mark w bst has (.inr out) mark))⟩)
    · have oldFar : y∈farSet (clip lo hi pre) := before ▸ far_sub mch (after ▸ atFar)
      refine mem_union_left _ (mem_sdiff.2 ⟨mem_filter.2 ⟨oldFar,?_⟩,fun ym=>seen (List.mem_toFinset.1 ym)⟩)
      intro mark
      apply no (carry_mark w bst has mark _)
      intro visit
      have within := clip_range lo hi _ y ((spine_members _).2 _ (List.mem_toFinset.1 atFar))
      exact seen (List.mem_filter.2 ⟨visit,by simpa [inRange] using within⟩)
  exact subset

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.own
#print axioms SplayLaminar.Arm.Capped.bad_after
