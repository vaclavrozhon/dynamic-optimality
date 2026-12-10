import SplayTraversal.MixedChildPairs
import SplayTraversal.MixedLedgerSum
import SplayTraversal.MixedLossFour

/-! Literal old-stock segments in a postorder batch. All future sources lie
outside a permanently finished interval. At most two nonterminal genuine
losses from this interval can ever reappear, independent of the initial tree. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary Finset Mixed Transfer
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n:Nat} {T:BinaryTree Nat} {w:Fin n→Nat}

private def stockLoss (T:BinaryTree Nat) (w:Fin n→Nat) (i:Fin n) (lo hi:Nat) :=
  (loss T w i).toFinset.filter (fun y=>lo≤y ∧ y≤hi)

theorem retired_losses (bst:T.IsBST) (has:∀i,w i∈T) {i:Fin n} {lo hi:Nat}
    (lowKey:lo∈T) (hiKey:hi∈T) (endStock:∀j:Fin n,i<j→w j<lo ∨ hi<w j) :
    (stockLoss T w i lo hi).card ≤ (terminal T w i).card+2 := by
  let D:=stockLoss T w i lo hi
  let U:=D \ terminal T w i
  let guards:Finset Nat:={lo,hi}
  have pre:=seq_bst bst w i.castSucc
  have own:=seq_member (has i) w i.castSucc
  have post:=IsBST_splay (state T w i) (w i) pre
  have lost {y:Nat} (ym:y∈D) : y∈loss T w i:=List.mem_toFinset.1 (mem_filter.1 ym).1
  have deliver (y:Nat) (ym:y∈U) :
      ∃z∈guards,z∈cone (splay (state T w i) (w i)) y:=by
    have ⟨dm,notLast⟩:=mem_sdiff.mp ym
    have ⟨ly,yh⟩:=(mem_filter.mp dm).2
    have seen:=Date.loss_seen pre own (lost dm)
    have later:∃j:Fin n,i<j ∧ y∈path T w j:=by
      by_contra! none
      exact notLast (mem_filter.2 ⟨List.mem_toFinset.2 seen,none⟩)
    obtain ⟨j,after,scope⟩:=later_pivot bst has seen later
    have present:y∈splay (state T w i) (w i):=Date.next_member.2 (visited_mem seen)
    rcases endStock j after with left|right
    · refine ⟨lo,by simp [guards],cone_convex post present scope ?_ (by omega) (by omega)⟩
      exact Date.next_member.2 (seq_member lowKey w i.castSucc)
    · refine ⟨hi,by simp [guards],cone_convex post present scope ?_ (by omega) (by omega)⟩
      exact Date.next_member.2 (seq_member hiKey w i.castSucc)
  choose send toGu inCone using deliver
  let tag (y:U) : guards := ⟨send y y.property,toGu y y.property⟩
  have inj:Function.Injective tag:=by
    intro a b eq
    have same:=congrArg Subtype.val eq
    change send _ a.property=send _ b.property at same
    apply Subtype.ext
    exact disjoint_losing_cones pre own (lost (mem_sdiff.1 a.property).1)
      (lost (mem_sdiff.1 b.property).1) (inCone _ a.property)
      (by rw [same];exact inCone _ b.property)
  have bound:U.card≤guards.card:=by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective tag inj
  have two:guards.card≤2:=by unfold guards;grw [card_insert_le,card_singleton]
  have cover:D⊆terminal T w i ∪ U:=by
    intro y dm
    by_cases last:y∈terminal T w i
    · exact mem_union_left _ last
    · exact mem_union_right _ (mem_sdiff.mpr ⟨dm,last⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left (bound.trans two) _))

theorem retired_segment (bst:T.IsBST) (has:∀i,w i∈T) {i:Fin n} {lo hi:Nat}
    (lowKey:lo∈T) (hiKey:hi∈T) (lowSource:hi<w i)
    (endStock:∀j:Fin n,i<j→w j<lo ∨ hi<w j)
    (keys:List Nat) (segment:keys <:+: path T w i)
    (within:∀y∈keys,lo≤y ∧ y≤hi) :
    keys.length ≤ 2*(terminal T w i).card+6 := by
  let mark:=fun y:Nat=>decide (lo≤y ∧ y≤hi)
  have pre:=seq_bst bst w i.castSucc
  have own:=seq_member (has i) w i.castSucc
  have pair:=block_loss pre own keys segment mark .R
    (fun f fm yes=>lower_is_right (w i) _ fm (lt_of_le_of_lt (of_decide_eq_true yes).2 lowSource))
    (by dsimp [mark];simp [Nat.not_le_of_gt lowSource])
    (fun y member=>decide_eq_true (within y member))
  have eq: (stockLoss T w i lo hi).card=((loss T w i).filter mark).length:=by
    have identity:stockLoss T w i lo hi=((loss T w i).filter mark).toFinset:=by ext y; simp [stockLoss,mark]
    rw [identity,List.toFinset_card_of_nodup ((Date.losses_nodup pre own).filter _)]
  change keys.length ≤ 2*((loss T w i).filter mark).length+2 at pair
  rw [←eq] at pair
  have term:=retired_losses bst has lowKey hiKey endStock
  omega

theorem retired_sum (bst:T.IsBST) (has:∀i,w i∈T) (old:Fin n→List Nat)
    (rows:∀i:Fin n,old i=[] ∨ ∃lo hi:Nat,lo∈T ∧ hi∈T ∧ hi<w i ∧
      (∀j:Fin n,i<j→w j<lo ∨ hi<w j) ∧ old i <:+: path T w i ∧
      (∀y∈old i,lo≤y ∧ y≤hi)) :
    (∑i:Fin n,(old i).length) ≤ 2*(names T w).card+6*n := by
  have each (i:Fin n) : (old i).length≤2*(terminal T w i).card+6:=by
    rcases rows i with nil|⟨lo,hi,lk,hk,s,d,seg,incl⟩
    · simp [nil]
    · exact retired_segment bst has lk hk s d _ seg incl
  calc
    _≤∑i:Fin n,(2*(terminal T w i).card+6):=sum_le_sum (fun i _=>each i)
    _=2*(∑i:Fin n,(terminal T w i).card)+6*n:=by
      rw [sum_add_distrib,←mul_sum]
      simp [Nat.mul_comm]
    _≤_:=Nat.add_le_add_right (Nat.mul_le_mul_left _ (terminal_sum T w)) _

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.retired_sum
