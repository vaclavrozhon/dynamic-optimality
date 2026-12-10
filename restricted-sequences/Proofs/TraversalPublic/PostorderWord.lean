import TraversalPublic.PostorderSplaySpecification
import SplayTraversal.PostorderRows

/-! Direct comparison of the original left-right-root traversal to the
three chronological indices in the 312-avoidance predicate. -/
namespace TraversalReview
open BinaryTree SplayTraversal.Physical
variable {α : Type}

theorem postorder_perm (Q : BinaryTree α) : (postorder Q).Perm Q.toKeyList := by
  induction Q with
  | nil => rfl
  | node x l r il ir =>
    simp only [postorder,toKeyList_node,List.append_assoc,List.singleton_append]
    exact il.append ((ir.append_right [x]).trans List.perm_append_comm)


theorem mem_postorder {Q : BinaryTree α} {x : α} : x∈postorder Q ↔ x∈Q :=
  (postorder_perm Q).mem_iff.trans mem_iff_mem_toKeyList.symm

variable [LinearOrder α]

private theorem assemble (L R : List α) (x : α) (lq : Avoid312 L.get) (rq : Avoid312 R.get)
    (below : ∀a∈L,a < x) (above : ∀a∈R,x < a) : Avoid312 (L++R++[x]).get := by
  let w := L++R++[x]
  have size : w.length = L.length+R.length+1 := by simp [w]; omega
  have atL (s : Fin w.length) (hs:s.val < L.length) : w.get s=L.get ⟨s.val,hs⟩ := by
    simp only [w,List.get_eq_getElem,List.getElem_append_left (show s.val < (L++R).length by simp;omega),
      List.getElem_append_left hs]
  have atR (s : Fin w.length) (start:L.length ≤ s.val) (stop:s.val < L.length+R.length) :
      w.get s=R.get ⟨s.val-L.length,by omega⟩ := by
    simp only [w,List.get_eq_getElem,List.getElem_append_left (show s.val < (L++R).length by simpa using stop),
      List.getElem_append_right start]
  have last (s : Fin w.length) (eq:s.val=L.length+R.length) : w.get s=x := by
    simp [w,List.get_eq_getElem,List.getElem_append_right (show (L++R).length ≤ s.val by simpa using eq.ge),eq]
  intro i j k ij jk bc ca
  change w.get j < w.get k at bc
  change w.get k < w.get i at ca
  have ij' : i.val < j.val := ij
  have jk' : j.val < k.val := jk
  have endBound : k.val < L.length+R.length+1 := size ▸ (show k.val < w.length from k.isLt)
  by_cases kl : k.val < L.length
  · rw [atL _ (by omega),atL _ kl] at bc
    rw [atL _ kl,atL _ (by omega)] at ca
    exact lq _ _ _ ij' jk' bc ca
  · by_cases il : i.val < L.length
    · have left := below _ (List.get_mem L ⟨i.val,il⟩)
      rw [←atL i il] at left
      by_cases kr:k.val < L.length+R.length
      · have right:=above _ (List.get_mem R ⟨k.val-L.length,by omega⟩)
        rw [←atR k (by omega) kr] at right
        exact ca.not_ge (left.trans right).le
      · have kk:=k.isLt
        rw [last k (by omega)] at ca
        exact ca.not_ge left.le
    · have kk:=k.isLt
      by_cases kr:k.val < L.length+R.length
      · rw [atR _ (by omega) (by omega),atR _ (by omega) kr] at bc
        rw [atR _ (by omega) kr,atR _ (by omega) (by omega)] at ca
        exact rq _ _ _ (show i.val-L.length < j.val-L.length by omega)
          (show j.val-L.length < k.val-L.length by omega) bc ca
      · have jr : j.val < L.length+R.length := by omega
        have right:=above _ (List.get_mem R ⟨j.val-L.length,by omega⟩)
        rw [←atR j (by omega) jr] at right
        rw [last k (by omega)] at bc
        exact bc.not_ge right.le

theorem postorder_avoids (Q : BinaryTree α) (bst : Q.IsBST) : Avoid312 (postorder Q).get := by
  induction Q with
  | nil => intro i; exact Fin.elim0 i
  | node x l r il ir =>
    exact assemble _ _ x (il (IsBST_left_of_IsBST bst)) (ir (IsBST_right_of_IsBST bst))
      (fun a h=>lt_of_IsBST_left _ _ _ bst (mem_postorder.mp h))
      (fun a h=>gt_of_IsBST_right _ _ _ bst (mem_postorder.mp h))

end TraversalReview
#print axioms TraversalReview.postorder_avoids
