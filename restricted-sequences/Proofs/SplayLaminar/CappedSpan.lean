import SplayLaminar.CappedRow
import SplayLaminar.ProperArm

/-! Boolean colored far contacts in a genuine dynamic one-arm interval.
    The coefficient of raw contacts is 2/(K+1), independently of the
    number of physical names in a single passive color. -/
namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

theorem boolean_le_price (f : Nat → Nat) (K : Nat) (S : Finset Nat) (xs : List Nat) :
    (colors f xs).card≤price f K S xs := by
  have sub : colors f xs ⊆ ((thinList f K S xs).toFinset.image f) ∪ heavy f K S xs.toFinset := by
    intro c cm
    obtain ⟨x,xm,fx⟩:=mem_image.mp cm
    by_cases low : (fiber f c S).card≤K
    · apply mem_union_left _
      exact mem_image.mpr ⟨x,List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_toFinset.mp xm, by simpa [light,Function.comp_def,fx] using low⟩),fx⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨cm,Nat.lt_of_not_ge low⟩)
  have union := (card_le_card sub).trans (card_union_le ..)
  exact union.trans (Nat.add_le_add_right ((card_image_le).trans (List.toFinset_card_le ..)) _)

theorem quiet (f : Nat → Nat) (C : Finset Nat) (K : Nat)
    {n lo hi : Nat} {T : BinaryTree Nat} (w : Fin n→Nat) (bst : T.IsBST) (has : ∀i,w i∈T)
    (i : Fin n) (bounds : lo≤hi) (out : w i<lo ∨ hi<w i) (empty : rowHits T w i lo hi=[]) :
    reserve f C K T w i.succ lo hi ≤ reserve f C K T w i.castSucc lo hi := by
  have eq : clip lo hi (splaySeq T w i.castSucc)=clip lo hi (splaySeq T w i.succ) := by
    rw [splaySeq_succ]
    exact quiet_shape _ (seq_bst bst _ _) (seq_member (has i) _ _) out bounds empty
  have sub : unmarkedFar T w i.succ lo hi⊆unmarkedFar T w i.castSucc lo hi := by
    intro y ym
    obtain ⟨here,no⟩ := mem_filter.1 ym
    refine mem_filter.2 ⟨eq ▸ here,?_⟩
    intro was
    apply no (carry_mark w bst has was _)
    intro touch
    have range := clip_range lo hi _ y ((spine_members _).2 _ (List.mem_toFinset.1 here))
    have hit : y∈rowHits T w i lo hi := List.mem_filter.2 ⟨touch,by simpa [inRange] using range⟩
    rw [empty] at hit
    exact List.not_mem_nil hit
  unfold reserve
  rw [eq]
  exact Nat.add_le_add_left (weak sub) _

theorem proper_far (f : Nat → Nat) (mono : Monotone f) (C : Finset Nat) (K : Nat)
    {n hi : Nat} {T : BinaryTree Nat} (w : Fin n → Nat) (bst : T.IsBST) (has : ∀i,w i∈T)
    (injective : Function.Injective w) (lo : Fin (n+1) → Nat) (a b : Fin (n+1)) (ab : a≤b)
    (bounds : ∀i∈during a b,lo i.castSucc≤hi)
    (active : ∀i∈during a b,hi<w i → ∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (cover : ∀i∈during a b,hi<w i → ∀y∈rowHits T w i (lo i.castSucc) hi,f y∈C)
    (leftIdle : ∀i∈during a b,w i<lo i.castSucc → rowHits T w i (lo i.castSucc) hi=[])
    (exterior : ∀i∈during a b,(w i<lo i.castSucc ∨ hi<w i) → lo i.succ=lo i.castSucc)
    (near : ∀i∈during a b,lo i.castSucc≤w i → w i≤hi → lo i.succ=w i+1 ∧
      ∃m : NearMatch,m.before=clip (w i) hi (splaySeq T w i.castSucc) ∧
        m.after=clip (w i+1) hi (splaySeq T w i.succ)) :
    (K+1)*(∑i∈during a b,if hi<w i then price f K (farSet (clip (lo i.castSucc) hi
                (splaySeq T w i.castSucc))) (rowHits T w i (lo i.castSucc) hi) else 0) ≤
      (K+1)*(3*(C.card*K)) +
      ∑i∈during a b,if hi<w i then
        (K+1)*(7*positive T w i (lo i.castSucc) hi+(localReceipts T w i (lo i.castSucc) hi).card)
          +2*(rowHits T w i (lo i.castSucc) hi).length else if lo i.castSucc≤w i then (K+1)*5 else 0 := by
  let hold := fun t => (K+1)*reserve f C K T w t (lo t) hi
  let work := fun i => if hi<w i then price f K (farSet (clip (lo i.castSucc) hi (splaySeq T w i.castSucc)))
                            (rowHits T w i (lo i.castSucc) hi) else 0
  let charge := fun i => if hi<w i then
        (K+1)*(7*positive T w i (lo i.castSucc) hi + (localReceipts T w i (lo i.castSucc) hi).card) +
        2*(rowHits T w i (lo i.castSucc) hi).length else if lo i.castSucc≤w i then (K+1)*5 else 0
  have step (i : Fin n) (im : i∈during a b) : (K+1)*work i + hold i.succ ≤ hold i.castSucc+charge i := by
    dsimp only [work,hold,charge]
    by_cases right : hi<w i
    · simp only [ite_eq_left right,exterior i im (.inr right)]
      have bill:=far_row f mono C K w bst has injective (bounds i im) i right (active i im right) (cover i im right)
      simpa only [Nat.mul_add,Nat.add_assoc] using bill
    · simp only [ite_eq_right right,Nat.mul_zero,Nat.zero_add]
      by_cases low : w i<lo i.castSucc
      · simp only [ite_eq_right low.not_ge,Nat.add_zero,exterior i im (.inl low)]
        exact Nat.mul_le_mul_left _ (quiet f C K w bst has i (bounds i im) (.inl low) (leftIdle i im low))
      · obtain ⟨adv,m,pre,post⟩:=near i im (Nat.le_of_not_gt low) (Nat.le_of_not_gt right)
        simp only [ite_eq_left (Nat.le_of_not_gt low),adv,← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (own f C K w bst has i (Nat.le_of_not_gt low) (Nat.le_of_not_gt right) m pre post)
  have total := time_telescope (fun i => (K+1)*work i) charge hold a b ab step
  have initial : hold a≤(K+1)*(3*(C.card*K)) :=
    Nat.mul_le_mul_left _ (reserve_start f C K T w a (lo a) hi)
  change (K+1)*(∑i∈during a b,work i)≤_+(∑i∈during a b,charge i)
  rw [Finset.mul_sum]
  omega

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.proper_far
#print axioms SplayLaminar.Arm.Capped.boolean_le_price
