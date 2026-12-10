import SplayTraversal.PostorderOldGeometry
import SplayTraversal.PostorderBatches

/-! The complete old-bank lower charge in a real postorder search word.
Every date, including the first search of each bank, is included. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary Finset Mixed
noncomputable section
variable {n: Nat} {T: BinaryTree Nat} {w: Fin n→Nat}

def oldLower (T: BinaryTree Nat) (w: Fin n→Nat) (S: Schedule w) (i: Fin n) : Finset Nat :=
  (path T w i).toFinset.filter (fun y=>y < low w (S.batch i))

theorem old_lower_sum (S: Schedule w) (bst: T.IsBST) (has: ∀i,w i∈T) : 
    (∑i: Fin n,(oldLower T w S i).card) ≤ 2*(names T w).card+6*n := by
  let old:=fun i: Fin n=>(path T w i).filter (fun y=>decide (y < low w (S.batch i)))
  have physical:=retired_sum bst has old
  have counts (i: Fin n) : (oldLower T w S i).card=(old i).length:=by
    have eq: oldLower T w S i=(old i).toFinset:=by ext y;simp [oldLower,old]
    rw [eq,List.toFinset_card_of_nodup ((visited_nodup _ (seq_bst bst w _)).filter _)]
  simp_rw [counts]
  apply physical
  intro i
  by_cases first: (S.batch i).val=0
  · left
    simp [old,low_zero first]
  · right
    obtain ⟨d,m,dr,mr,ml,dm,high,dead⟩:=S.batch_guard (Nat.pos_of_ne_zero first)
    have ri:=S.batch_le i
    have di: d < i:=show d.val < i.val by
      have ri': (S.batch i).val ≤ i.val:=ri
      omega
    have mi:=mr.trans_le ri
    have larger: w m < w i:=by have h:=(S.batch_bounds i).1;omega
    have since: ∀j: Fin n,d < j→j < i→w d < w j:=by
      intro j dj ji
      exact high j (show (S.batch i).val ≤ j.val by have u: d.val < j.val:=dj;omega) ji.le
    have eq: old i=(path T w i).filter (fun y=>decide (y≤w m)):=by
      dsimp only [old]
      rw [←ml]
      simp
    refine ⟨w d,w m,has d,has m,larger,fun j ij=>dead j (ri.trans ij.le),?_,?_⟩
    · rw [eq]
      by_cases rec: i=S.batch i
      · apply record_segment bst has mi _ larger
        intro j mj ji
        have jr: j < S.batch i:=ji.trans_le rec.le
        have below:=earlier_low (w:=w) jr
        have dif: w j≠w m:=S.injective.ne mj.ne'
        omega
      · obtain ⟨p,next,sp,pi,idle⟩:=S.batch_predecessor rec
        apply predecessor_segment bst has pi next _ larger
        intro j pj ji
        have maxp:=S.batch_value p
        rw [sp] at maxp
        exact maxp.trans_lt (idle j pj ji)
    · intro y ym
      rw [eq] at ym
      have ⟨visit,small⟩:=List.mem_filter.1 ym
      exact ⟨lower_barrier bst has di since (high i ri le_rfl) visit, of_decide_eq_true small⟩

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.old_lower_sum
