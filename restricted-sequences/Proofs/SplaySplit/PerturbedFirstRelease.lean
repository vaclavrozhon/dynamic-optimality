import SplayLaminar.PacketReleaseDates
import SplayLaminar.PacketRetirementSingles
import SplaySplit.PerturbedHolderGeometry

namespace SplaySplit.Perturbed.Packet.Retirement
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Physical.GapHolder
open SplayTraversal.Fringe DequeSplay DequeSplay.StaticPath SplayLaminar.Arm.Capped Finset
open SplayLaminar.Packet SplayLaminar.Packet.Retirement
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem same_seam {T : BinaryTree Nat} (bst : T.IsBST) {x lo y z : Nat} (xt:x∈T)
    (left:x<y ∧ ¬InGap lo x (whereLower y none T) ∧ ∃a,lo≤a ∧ a<x ∧ Adjacent y a (SplayTraversal.Physical.visited T x))
    (right:x<z ∧ ¬InGap lo x (whereLower z none T) ∧ ∃a,lo≤a ∧ a<x ∧ Adjacent z a (SplayTraversal.Physical.visited T x)) :
    y=z := by
  let E:Finset Nat:={y,z}
  have bd:E.card≤1:=SplaySplit.Perturbed.Holder.release_seam bst x lo xt E (by
    intro k h
    rcases Finset.mem_insert.1 h with rfl|other
    · exact left
    · exact (Finset.mem_singleton.1 other) ▸ right)
  exact Finset.card_le_one.1 bd _ (by simp [E]) _ (by simp [E])

/-- Translate a present retiring holder, observed in the untouched full
BST, back to its identical edge in the originally clipped arm. -/
theorem initial_from_native {n : Nat} (state : Fin (n+1)→DequeSplay.Tree) {f y p}
    (date : Fin (n+1)) (clean : ∀i : Fin n,i.succ≤date → QuietFor f y (state i.castSucc) (state i.succ))
    {T : BinaryTree Nat} (bst : T.IsBST) (inT : y∈T) (lo hi : Nat) (atDate : state date=clip lo hi T)
    (ly : lo≤y) (yh : y≤hi) (lp : lo≤p) (ph : p≤hi) (other : f p≠f y)
    (holder : whereLower y none T=some p) : (y,some p)∈holders none (state 0) := by
  have within:y∈(clip lo hi T).inorder:=by
    rw [clip_filter _ bst]
    exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 inT,decide_eq_true ⟨ly,yh⟩⟩
  have exactOwner:=clip_preserves_interior bst ly yh lp ph holder
  have current:(y,some p)∈holders none (state date):=by
    rw [atDate,←exactOwner]
    exact stored (clip_order _ _ _ bst) none within
  exact foreign_through state date current other clean 0 (Fin.zero_le _)

/-- A native physical member of each unmatched packet occurrence is
provided. If its real holder belongs to the retiring interval, only
the initial holder color of that packet is needed. The resulting size has
no dependence on the number of physical members represented by a packet. -/
theorem initial_packet_singles {n : Nat} {γ : Type*} [DecidableEq γ]
    (sites : Finset (Fin n×γ)) (keys : Finset Nat) (dates : Finset (Fin n)) (packets : Finset γ)
    (f : Nat→Nat) (pack : Nat→γ) (oldColor : γ→Nat) (y : Fin n×γ→Nat)
    (tree : Fin n→BinaryTree Nat) (w : Fin n→Nat) (lo : Fin (n+1)→Nat)
    (clock : Monotone lo) (bst : ∀i∈dates,(tree i).IsBST) (has : ∀i∈dates,w i∈tree i)
    (next : ∀i∈dates,lo i.succ=w i+1)
    (separate : ∀i∈dates,∀p∈keys,∀q∈keys,lo i.castSucc≤p→p<w i→w i<q→f p≠f q)
    (marked : ∀s∈sites,s.1∈dates ∧ s.2∈packets ∧ pack (y s)=s.2 ∧ w s.1<y s ∧
      ∃a,lo s.1.castSucc≤a ∧ a<w s.1 ∧ Adjacent (y s) a (SplayTraversal.Physical.visited (tree s.1) (w s.1)))
    (origin : ∀s∈sites,∀p,whereLower (y s) none (tree s.1)=some p→lo s.1.castSucc≤p→p<w s.1→
      p∈keys ∧ f p=oldColor s.2) :
    sites.card≤dates.card+packets.card := by
  let exceptional:=fun s : Fin n×γ=>¬InGap (lo s.1.castSucc) (w s.1) (whereLower (y s) none (tree s.1))
  let A:=sites.filter exceptional
  let B:=sites.filter (fun s=>¬exceptional s)
  have first:A.card≤dates.card:=by
    apply card_le_card_of_injOn Prod.fst (fun s sm=>(marked s (mem_filter.1 sm).1).1)
    intro s sm t tm eq
    obtain ⟨i,p⟩:=s
    obtain ⟨j,q⟩:=t
    change i=j at eq;subst j
    obtain ⟨ds,_,p1,h1,m1⟩:=marked (i,p) (mem_filter.1 sm).1
    obtain ⟨_,_,p2,h2,m2⟩:=marked (i,q) (mem_filter.1 tm).1
    have link:=same_seam (bst i ds) (has i ds) ⟨h1,(mem_filter.1 sm).2,m1⟩ ⟨h2,(mem_filter.1 tm).2,m2⟩
    exact Prod.ext rfl (p1.symm.trans ((congrArg pack link).trans p2))
  have last:B.card≤packets.card:=by
    apply card_le_card_of_injOn Prod.snd (fun s sm=>(marked s (mem_filter.1 sm).1).2.1)
    intro s sm t tm eq
    obtain ⟨i,p⟩:=s
    obtain ⟨j,q⟩:=t
    change p=q at eq;subst q
    have one:=mem_filter.1 sm
    have two:=mem_filter.1 tm
    have ip:InGap (lo i.castSucc) (w i) (whereLower (y (i,p)) none (tree i)) :=not_not.1 one.2
    have jp:InGap (lo j.castSucc) (w j) (whereLower (y (j,p)) none (tree j)) :=not_not.1 two.2
    obtain ⟨a,ao,leftA,rightA⟩:=ip
    obtain ⟨b,bo,leftB,rightB⟩:=jp
    obtain ⟨ak,tagA⟩:=origin _ one.1 a ao leftA rightA
    obtain ⟨bk,tagB⟩:=origin _ two.1 b bo leftB rightB
    have same:=release_date_unique f lo clock w (·∈dates) keys next separate
      (marked _ one.1).1 (marked _ two.1).1 ak bk leftA rightA leftB rightB (tagA.trans tagB.symm)
    exact Prod.ext same rfl
  have partition:=Finset.card_filter_add_card_filter_not (s:=sites) exceptional
  change A.card+B.card=sites.card at partition
  omega

end
end SplaySplit.Perturbed.Packet.Retirement

#print axioms SplaySplit.Perturbed.Packet.Retirement.initial_packet_singles
