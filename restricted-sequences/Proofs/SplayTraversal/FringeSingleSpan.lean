import SplayTraversal.FringeSingleRow
import SplayTraversal.FringeSpanTime

/-! A native fixed-interval theorem for the true sum of occupied singleton
labels on a virgin time span. Its startup counts physical names, regardless of
the distances between their ranks in the natural-number encoding. -/
namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

theorem clip_filter (T : BinaryTree Nat) (bst : T.IsBST) (lo hi : Nat) :
    (clip lo hi T).inorder=T.toKeyList.filter (inRange lo hi) := by
  induction T with
  | nil=>rfl
  | node k l r il ir=>
    have lh:=il (IsBST_left_of_IsBST bst)
    have rh:=ir (IsBST_right_of_IsBST bst)
    by_cases low:k<lo
    · have nilL:l.toKeyList.filter (inRange lo hi)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro y ym
        have below:=lt_of_IsBST_left _ _ _ bst (mem_iff_mem_toKeyList.mpr ym)
        simp [inRange, show ¬lo≤y by omega]
      simp [clip,low,BinaryTree.toKeyList,lh,rh,inRange,low.not_ge,nilL] at *
    · by_cases high:hi<k
      · have nilR:r.toKeyList.filter (inRange lo hi)=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro y ym
          have above:=gt_of_IsBST_right _ _ _ bst (mem_iff_mem_toKeyList.mpr ym)
          simp [inRange,show ¬y≤hi by omega]
        simp [clip,low,high,BinaryTree.toKeyList,lh,rh,inRange,high.not_ge,nilR] at *
      · simp [clip,low,high,Tree.inorder,BinaryTree.toKeyList,lh,rh,inRange,show lo≤k by omega,show k≤hi by omega]

theorem reserve_le {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (bst : T.IsBST)
    (a : Fin (m+1)) (lo hi : Nat) : reserve T w a lo hi≤5*(T.toKeyList.filter (inRange lo hi)).length := by
  let t:=clip lo hi (splaySeq T w a)
  have r:(rightSpine t).length≤t.inorder.length:=(right_sublist t).length_le
  have l:(leftSpine t).length≤t.inorder.length:=by
    simpa [reverse_inorder] using (right_sublist (reverseTree t)).length_le
  have small:badSet T w a lo hi⊆t.inorder.toFinset := by
    intro y hy
    obtain s|s:=(mem_bad.mp hy).1
    · exact List.mem_toFinset.mpr ((spine_members t).2 y s)
    · exact List.mem_toFinset.mpr ((spine_members t).1 y s)
  have b:=(Finset.card_le_card small).trans (List.toFinset_card_le ..)
  have eq:t.inorder=T.toKeyList.filter (inRange lo hi) := by rw [show t=_ by rfl,clip_filter _ (seq_bst bst _ _),seq_keys]
  change 2*((rightSpine t).length+(leftSpine t).length)+_≤_
  rw [←eq]; omega

/-- No work or positive-row fee is charged on a date missing the interval. 
The 'future' premise can be supplied locally for every actually hit key. -/
theorem singleton_span_local {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀q∈T,∃i,w i=q)
    (av : Avoid231 w) (distinct : Function.Injective w) (bounds : lo≤hi)
    (a b : Fin (m+1)) (period : a ≤ b)
    (out : ∀i∈during a b,w i<lo ∨ hi<w i)
    (future : ∀i∈during a b,∀y∈rowHits T w i lo hi,∃d : Fin m,i < d ∧ w d=y) :
    (∑i∈during a b,(rowHits T w i lo hi).length) ≤
       5*(T.toKeyList.filter (inRange lo hi)).length+
       7*(∑i∈during a b,positive T w i lo hi)+(∑i∈during a b,(receiptKeys T w i lo hi).card) := by
  have sum:=time_telescope (fun i=>(rowHits T w i lo hi).length)
    (fun i=>7*positive T w i lo hi+(receiptKeys T w i lo hi).card) (fun t=>reserve T w t lo hi) a b period
    (fun i hi'=>by simpa only [Nat.add_assoc] using single_row w bst has exhaustive av distinct bounds i (out i hi') (future i hi'))
  have start:=reserve_le T w bst a lo hi
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  omega

/-- In a normalized preorder the original future-key assumption follows
from virginity: no previous target lies in [lo,hi] before the given stop. -/
theorem singleton_span {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀q∈T,∃i,w i=q)
    (av : Avoid231 w) (distinct : Function.Injective w) (bounds : lo≤hi)
    (a b : Fin (m+1)) (period : a ≤ b) (virgin : ∀i : Fin m,i.val < b.val → w i<lo ∨ hi<w i) :
    (∑i∈during a b,(rowHits T w i lo hi).length) ≤
       5*(T.toKeyList.filter (inRange lo hi)).length+
       7*(∑i∈during a b,positive T w i lo hi)+(∑i∈during a b,(receiptKeys T w i lo hi).card) := by
  apply singleton_span_local w bst has exhaustive av distinct bounds a b period (fun i h=>virgin i (during_mem.mp h).2)
  intro i im y hit
  have ⟨seen,range⟩:=List.mem_filter.mp hit
  have keys := mem_iff_mem_toKeyList.mp (visited_mem seen)
  rw [seq_keys] at keys
  obtain ⟨d,eq⟩:=exhaustive y (mem_iff_mem_toKeyList.mpr keys)
  refine ⟨d,?_,eq⟩
  by_contra ne
  have dsmall : d.val ≤ i.val := le_of_not_gt ne
  have bad:=virgin d (lt_of_le_of_lt dsmall (during_mem.mp im).2)
  simp only [inRange,decide_eq_true_eq] at range
  omega

#print axioms singleton_span
#print axioms singleton_span_local
end SplayTraversal.Fringe
