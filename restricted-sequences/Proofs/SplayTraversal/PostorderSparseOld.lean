import SplayTraversal.PostorderSparseSegment
import SplayTraversal.PostorderBatches

/-! Old-bank charges for arbitrary unused physical dictionary keys. The
threshold is one plus the largest prior *physical* query, or zero at the
first batch. Ghost separators in consecutive requested-rank gaps are
disjoint across the entire word. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary Finset Mixed
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {T : BinaryTree Nat} {w v : Fin n→Nat}

def sparseOld (T : BinaryTree Nat) (w v : Fin n→Nat) (S : Schedule v) (i : Fin n) : Finset Nat :=
  (path T w i).toFinset.filter (fun y=>y < low w (S.batch i))

private def ghost (T : BinaryTree Nat) (w : Fin n→Nat) (i : Fin n) : Finset Nat :=
  (path T w i).toFinset.filter (fun y=> w i < y ∧ ∀j:Fin n,w i < w j → y < w j)

private theorem ghost_sum (T : BinaryTree Nat) (w : Fin n→Nat) (inj : Function.Injective w) :
    (∑i,(ghost T w i).card) ≤ (names T w).card := by
  have dis : ∀i∈(univ:Finset (Fin n)),∀j∈univ,i≠j→Disjoint (ghost T w i) (ghost T w j):=by
    intro i _ j _ ne
    apply disjoint_left.2
    intro y yi yj
    have ⟨_,iy,upperI⟩:=mem_filter.1 yi
    have ⟨_,jy,upperJ⟩:=mem_filter.1 yj
    rcases lt_or_gt_of_ne (inj.ne ne) with lt|gt
    · exact (upperI j lt).asymm jy
    · exact (upperJ i gt).asymm iy
  rw [←card_biUnion dis]
  apply card_le_card
  intro y ym
  obtain ⟨i,_,yi⟩:=mem_biUnion.1 ym
  exact mem_biUnion.2 ⟨i,mem_univ _,(mem_filter.1 yi).1⟩

theorem sparse_old_sum (S : Schedule v) (ord : ∀i j,w i < w j ↔ v i < v j)
    (bst : T.IsBST) (has : ∀i,w i∈T) :
    (∑i,(sparseOld T w v S i).card) ≤ 4*(names T w).card+6*n := by
  have inj:Function.Injective w:=by
    intro i j eq
    apply S.injective
    apply le_antisymm <;> apply le_of_not_gt
    · exact fun h=>((ord _ _).2 h).ne eq.symm
    · exact fun h=>((ord _ _).2 h).ne eq
  have each (i:Fin n) :
      (sparseOld T w v S i).card ≤ 2*(terminal T w i).card+6+2*(ghost T w i).card:=by
    by_cases first:(S.batch i).val=0
    · simp [sparseOld,low_zero first]
    obtain ⟨d,m,dr,mr,ml,dm,high,dead⟩:=S.batch_guard (Nat.pos_of_ne_zero first)
    have ri:=S.batch_le i
    have di : d < i := show d.val < i.val by have hi:(S.batch i).val ≤ i.val:=ri;omega
    have mi:=mr.trans_le ri
    have mx : w m < w i:=(ord _ _).2 (by have b:=(S.batch_bounds i).1;omega)
    have loc : w m+1=low w (S.batch i):=by
      obtain ⟨k,kr,ke⟩:=low_attained (w:=w) (Nat.pos_of_ne_zero first)
      have cap:=earlier_low (w:=w) mr
      have small:=earlier_low (w:=v) kr
      have km:v k≤v m:=by omega
      have physical:w k≤w m:=le_of_not_gt (fun hi=>km.not_gt ((ord _ _).1 hi))
      omega
    have guard:∀y∈path T w i,w d≤y:=by
      intro y hit
      apply lower_barrier bst has di _ ((ord _ _).2 (high i ri le_rfl)) hit
      intro j dj ji
      apply (ord _ _).2
      exact high j (show (S.batch i).val ≤ j.val by have h:d.val < j.val:=dj;omega) ji.le
    have closed : ∀j:Fin n,i < j → w j < w d ∨ w m < w j:=by
      intro j ij
      exact (dead j (ri.trans ij.le)).imp ((ord _ _).2) ((ord _ _).2)
    have eq : sparseOld T w v S i=throughCut T w i (w m):=by
      ext z
      simp [sparseOld,throughCut,←loc]
    rw [eq]
    by_cases rec:i=S.batch i
    · let ks:=(path T w i).filter (fun y=>decide (y≤w m))
      have eqs:throughCut T w i (w m)=ks.toFinset:=by ext z;simp [throughCut,ks]
      rw [eqs,List.toFinset_card_of_nodup ((visited_nodup _ (seq_bst bst w _)).filter _)]
      have segment : ks <:+: path T w i:=by
        apply record_segment bst has mi _ mx
        intro j mj ji
        have jr:j < S.batch i:=ji.trans_le rec.le
        have h:=earlier_low (w:=v) jr
        have different:=S.injective.ne mj.ne'
        apply (ord _ _).2
        omega
      have bill:=retired_segment bst has (has d) (has m) mx closed ks segment (fun y hit=>
        ⟨guard _ (List.mem_filter.1 hit).1, of_decide_eq_true (List.mem_filter.1 hit).2⟩)
      dsimp only [ks, path, state] at bill ⊢
      omega
    · obtain ⟨p,next,sp,pi,idle⟩:=S.batch_predecessor rec
      have large:w i < w p:=(ord _ _).2 (by omega)
      have asleep : ∀j:Fin n,p < j → j < i → w p < w j:=by
        intro j pj ji
        have bound:=S.batch_value p
        rw [sp] at bound
        exact (ord _ _).2 (bound.trans_lt (idle j pj ji))
      have bill:=sparse_predecessor_old bst has pi asleep large (has d) (has m) mx guard closed
      have sub:gapHits T w i (w p)⊆ghost T w i:=by
        intro y ym
        obtain ⟨path,iy,yp⟩:=mem_filter.1 ym
        refine mem_filter.2 ⟨path,iy,?_⟩
        intro j ij
        have vj:=(ord _ _).1 ij
        have rank : v p≤v j:=by omega
        exact yp.trans_le (le_of_not_gt (fun h=>rank.not_gt ((ord _ _).1 h)))
      have :=card_le_card sub
      omega
  calc
    _ ≤ ∑i:Fin n,(2*(terminal T w i).card+6+2*(ghost T w i).card) :=
      sum_le_sum (fun i _=>each i)
    _ = 2*(∑i,(terminal T w i).card)+6*n+2*(∑i,(ghost T w i).card) := by
      simp [sum_add_distrib,mul_sum,Nat.mul_comm]
    _ ≤ _ := by have a:=terminal_sum T w;have b:=ghost_sum T w inj;omega

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.sparse_old_sum
