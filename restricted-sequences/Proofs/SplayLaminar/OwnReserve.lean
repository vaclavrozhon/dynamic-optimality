import SplayLaminar.FarReserve
import Mathlib.Tactic

/-! The far-side reserve at a true minimum deletion grows by at most
five, even if the physical row contains arbitrarily many near contacts
or historical frames.  The proof preserves each untouched marker on
its original search history rather than restarting the reserve. -/
namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.RootPreparation DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

theorem length_depth (a : Tree) : (rightSpine a).length=rightDepth a := by
  induction a with
  | nil => rfl
  | node x l r il ir => simp [SplayTraversal.Fringe.rightSpine,rightDepth,ir]

theorem own_reserve {n lo hi : Nat} {T : BinaryTree Nat} (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (i : Fin n) (lower : lo≤w i) (upper : w i≤hi)
    (m : NearMatch) (before : m.before=clip (w i) hi (splaySeq T w i.castSucc))
    (after : m.after=clip (w i+1) hi (splaySeq T w i.succ)) :
    farReserve T w i.succ (w i+1) hi ≤ farReserve T w i.castSucc lo hi+5 := by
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
  have h1 := (card_le_card contained).trans (card_union_le ..)
  have h2 := card_union_le b gained
  have budget : a.card≤b.card+3 := by omega
  have depth := m.depth
  rw [←length_depth,←length_depth,before,after] at depth
  change (rightSpine (clip (x+1) hi (splaySeq T w i.succ))).length≤
    (rightSpine (clip x hi (splaySeq T w i.castSucc))).length+1 at depth
  have init := passive_reserve T w i.castSucc (r:=hi) lower
  change farReserve T w i.succ (x+1) hi≤_+5
  apply (le_trans · (Nat.add_le_add_right init 5))
  unfold farReserve
  change 2*(rightSpine (clip (x+1) hi (splaySeq T w i.succ))).length+a.card≤
    2*(rightSpine (clip x hi (splaySeq T w i.castSucc))).length+b.card+5
  omega

#print axioms own_reserve
end
end SplayLaminar.Arm
