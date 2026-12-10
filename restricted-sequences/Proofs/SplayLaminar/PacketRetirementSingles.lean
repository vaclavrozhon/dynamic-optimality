import SplayLaminar.PacketCutDebt

namespace SplayLaminar.Packet.Retirement
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Physical.GapHolder
open SplayTraversal.Fringe DequeSplay.StaticPath SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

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
      ∃a,lo≤a ∧ a<x ∧ Mates (descend T x).2 y a) :
    E.card + mass f S (holders none (clip x hi T)) ≤
      1+2*(S.filter (fun p=>lo≤p ∧ p<x)).card+mass f S (holders none (clip lo hi T)) := by
  let old:=fun y=>whereLower y none T
  let A:=E.filter (fun y=>¬InGap lo x (old y))
  let P:=S.filter (fun p=>lo≤p ∧ p<x)
  let group:=fun p : Nat=>E.filter (fun y=>old y=some p)
  let U:=P.biUnion group
  let D:=E.filter (fun y=>∃p,old y=some p ∧ lo≤p ∧ p<x ∧ p∉S)
  have capA:A.card≤1:=by
    apply release_seam bst x lo has
    intro y ym
    obtain ⟨ye,out⟩:=mem_filter.1 ym
    obtain ⟨_,xy,_,a,ga⟩:=charge y ye
    exact ⟨xy,out,a,ga⟩
  have fixed (p : Nat) (pm:p∈P) : (group p).card≤2:=by
    apply charged_at_most_two bst x has (some p)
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
    have searched:y∈visited T x:=by
      have adj:=mates_adj mat
      rw [visited_native bst has]
      apply List.mem_append_left
      change y∈rayKeys (descend T x).2
      obtain ⟨l,r,e|e⟩:=adj <;> rw [e] <;> simp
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

theorem physical_cut_singles {T : BinaryTree Nat} (bst : T.IsBST) {x : Nat} (has : x∈T)
    (f : Nat→Nat) (S E : Finset Nat) (lo hi : Nat) (lx : lo≤x)
    (separate : ∀p y,lo≤p → p<x → x<y → y≤hi → f p≠f y)
    (charge : ∀y∈E,y∈S ∧ x<y ∧ y≤hi ∧ ∃a,lo≤a ∧ a<x ∧ Mates (descend T x).2 y a) :
    E.card + mass f S (holders none (clip x hi T)) ≤
      1+2*(S.filter (fun p=>lo≤p ∧ p<x)).card+mass f S (holders none (clip lo hi T)) :=
  physical_cut_singles_on bst has f S E lo hi lx (fun p _ y _=>separate p y) charge

end
end SplayLaminar.Packet.Retirement
#print axioms SplayLaminar.Packet.Retirement.physical_cut_singles
