import SplaySplit.PerturbedHolderGeometry

/-! Interior-source singleton invoice with an explicit physical-key fee.
The holder reserve is the same one as in the ordinary arm argument.
Only actual extra-single keys inside the counted set are charged. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Physical.GapHolder
open SplayTraversal.Fringe DequeSplay.StaticPath SplayLaminar.Arm.Capped Finset
open SplayLaminar.Packet.Retirement
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Holder
private theorem lower_owner_mem {T : BinaryTree Nat} {y p : Nat} (old : Option Nat)
    (owner : whereLower y old T=some p) : old=some p ∨ p∈T := by
  induction T generalizing old with
  | nil => exact .inl owner
  | node v l r il ir =>
    by_cases eq : y=v
    · exact .inl (by simpa [whereLower,eq] using owner)
    · by_cases lt:y<v
      · rcases il old (by simpa [whereLower,eq,lt] using owner) with was|live
        · exact .inl was
        · exact .inr (.left live)
      · rcases ir (some v) (by simpa [whereLower,eq,lt] using owner) with was|live
        · have veq:=Option.some.inj was
          subst v;exact .inr .here
        · exact .inr (.right live)

/-- Every true high frame paired to a retiring low is priced even before
sparse projection. One seam and at most two singles per selected retiring
name supplement the literal drop of unselected-holder liability. -/
theorem physical_cut_singles_on {T : BinaryTree Nat} (bst : T.IsBST) {x : Nat} (has : x∈T)
    (f : Nat→Nat) (S E : Finset Nat) (lo hi : Nat) (lx : lo≤x)
    (separate : ∀p∈T,∀y∈T,lo≤p → p<x → x<y → y≤hi → f p≠f y)
    (charge : ∀y∈E,y∈S ∧ x<y ∧ y≤hi ∧
      ∃a,lo≤a ∧ a<x ∧ Adjacent y a (SplayTraversal.Physical.visited T x)) :
    E.card + mass f S (holders none (clip x hi T)) ≤
      1+2*(S.filter (fun p=>lo≤p ∧ p<x)).card+mass f S (holders none (clip lo hi T)) := by
  let old:=fun y=>whereLower y none T
  let A:=E.filter (fun y=>¬InGap lo x (old y))
  let P:=S.filter (fun p=>lo≤p ∧ p<x)
  let group:=fun p : Nat=>E.filter (fun y=>old y=some p)
  let U:=P.biUnion group
  let D:=E.filter (fun y=>∃p,old y=some p ∧ lo≤p ∧ p<x ∧ p∉S)
  have capA:A.card≤1:=by
    apply SplaySplit.Perturbed.Holder.release_seam bst x lo has
    intro y ym
    obtain ⟨ye,out⟩:=mem_filter.1 ym
    obtain ⟨_,xy,_,a,ga⟩:=charge y ye
    exact ⟨xy,out,a,ga⟩
  have fixed (p : Nat) (pm:p∈P) : (group p).card≤2:=by
    apply SplaySplit.Perturbed.Holder.charged_at_most_two bst x has (some p)
    intro y ym
    obtain ⟨ye,eq⟩:=mem_filter.1 ym
    obtain ⟨_,xy,_,a,_,ax,mat⟩:=charge y ye
    exact ⟨xy,eq,a,ax,mat⟩
  have capU:U.card≤2*P.card:=by
    have v:=Finset.card_biUnion_le (s:=P) (t:=group)
    have total:=Finset.sum_le_sum fixed
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm 2] using v.trans total
  have capD:D.card+mass f S (holders none (clip x hi T)) ≤ mass f S (holders none (clip lo hi T)):=by
    apply cut_budget bst f S D lo x hi lx
    intro y ym
    obtain ⟨ye,p,eq,lp,px,unselected⟩:=mem_filter.1 ym
    obtain ⟨sel,xy,yh,a,la,ax,mat⟩:=charge y ye
    have searched : y ∈ visited T x := (native_adj_hits mat).1
    have owner : p∈T := (lower_owner_mem none eq).resolve_left (by simp)
    exact ⟨visited_mem searched,xy.le,yh,sel,p,eq,lp,px,unselected,separate p owner y (visited_mem searched) lp px xy yh⟩
  have all:E⊆A∪U∪D:=by
    intro y ym
    by_cases q:InGap lo x (old y)
    · obtain ⟨p,eq,lp,px⟩:=q
      by_cases pick:p∈S
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨p,mem_filter.2 ⟨pick,lp,px⟩,
          mem_filter.2 ⟨ym,eq⟩⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨ym,p,eq,lp,px,pick⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨ym,q⟩))
  have counts:=card_le_card all
  have a1:=card_union_le (A∪U) D
  have a2:=card_union_le A U
  change _≤1+2*P.card+_
  omega

end Holder

namespace Packing

/-- Selected retained singleton contacts pay the ordinary holder invoice
and at most one unit for each actual extra-single key in the selected set. -/
theorem own_single_budget {T : BinaryTree Nat} {x lo hi : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (lx : lo ≤ x) (f : Nat → Nat) (S E : Finset Nat)
    (picked : ∀ y ∈ E, y ∈ S ∧ (y,.single) ∈ p.tape (x+1) hi)
    (sep : ∀ a ∈ T, ∀ y ∈ T, lo ≤ a → a < x → x < y → y ≤ hi → f a ≠ f y) :
    E.card + mass f S (holders none (clip x hi T)) ≤
      3 + (E.filter (fun y => y ∈ p.extraKeys)).card +
      (E.filter (fun y => ∃ q, q < lo ∧ q < x ∧ Adjacent y q (visited T x))).card +
      2 * (S.filter (fun a => lo ≤ a ∧ a < x)).card +
      mass f S (holders none (clip lo hi T)) := by
  let ray := hitsIn (x+1) hi T x
  let bad := E.filter (fun y => y ∈ p.extraKeys)
  let edge := E.filter (fun y => Extreme y ray)
  let low := E.filter (fun y => ∃ q, q < lo ∧ q < x ∧ Adjacent y q (visited T x))
  let retired := E.filter (fun y => ∃ q, lo ≤ q ∧ q < x ∧ Adjacent y q (visited T x))
  have part (y : Nat) (ym : y ∈ E) := p.own_single_partition (lo := lo) path bst has (picked y ym).2
  have ends : edge.card ≤ 2 := extreme_count edge ray
    (fun y ym => (part y (mem_filter.1 ym).1).1) (fun _ ym => (mem_filter.1 ym).2)
  have sub : E ⊆ bad ∪ edge ∪ low ∪ retired := by
    intro y ym
    rcases (part y ym).2 with paid | endpoint | below | retiring
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨ym,paid⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ym,endpoint⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ym,below⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨ym,retiring⟩)
  have cut := Holder.physical_cut_singles_on bst has f S retired lo hi lx sep (by
    intro y ym
    obtain ⟨ye,mat⟩ := mem_filter.1 ym
    obtain ⟨_,xy,yh⟩ := p.tape_seen (picked y ye).2
    exact ⟨(picked y ye).1,by omega,yh,mat⟩)
  have n1 := card_le_card sub
  have n2 := card_union_le (bad ∪ edge ∪ low) retired
  have n3 := card_union_le (bad ∪ edge) low
  have n4 := card_union_le bad edge
  change E.card + _ ≤ 3 + bad.card + low.card + 2 * _ + _
  omega

end Packing
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.Holder.physical_cut_singles_on
#print axioms SplaySplit.Perturbed.Packing.own_single_budget
