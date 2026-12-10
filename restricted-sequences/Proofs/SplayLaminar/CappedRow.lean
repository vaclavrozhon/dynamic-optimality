import SplayLaminar.CappedPairCost
import SplayLaminar.CappedReserve
import SplayTraversal.SparseSingleton

namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.RightCompiler Finset Classical
noncomputable section

def price (f : Nat → Nat) (K : Nat) (S : Finset Nat) (xs : List Nat) :=
  (thinList f K S xs).length + (heavy f K S xs.toFinset).card

theorem far_row (f : Nat → Nat) (mono : Monotone f) (C : Finset Nat) (K : Nat)
    {n lo hi : Nat} {T : BinaryTree Nat} (w : Fin n → Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (distinct : Function.Injective w) (bounds : lo≤hi) (i : Fin n)
    (right : hi<w i) (active : ∀y∈rowHits T w i lo hi,InComponent w i y)
    (cover : ∀y∈rowHits T w i lo hi, f y∈C) :
    (K+1)*(price f K (farSet (clip lo hi (splaySeq T w i.castSucc))) (rowHits T w i lo hi) +
      reserve f C K T w i.succ lo hi) ≤
    (K+1)*(reserve f C K T w i.castSucc lo hi +
      7*positive T w i lo hi + (localReceipts T w i lo hi).card) + 2*(rowHits T w i lo hi).length := by
  classical
  let tree:=splaySeq T w i.castSucc
  let xs:=rowHits T w i lo hi
  let spine:=farSet (clip lo hi tree)
  let un:=unmarkedFar T w i.castSucc lo hi
  let later:=unmarkedFar T w i.succ lo hi
  obtain ⟨m,bf,af,tapeEq,eq⟩:=genuine_tape_right tree (seq_bst bst _ _) (seq_member (has i) _ _) right bounds
  change contacts m=xs at eq
  have ord : m.before.Ordered := bf ▸ clip_order _ _ _ (seq_bst bst _ _)
  have pair := pair_cost f mono C K m ord (eq ▸ cover)
  have dense := matching_heavy f mono K m ord
  rw [bf,af,eq] at pair
  rw [bf,eq] at dense
  let singles:=thinList f K spine (singleKeys m)
  let Q:=singles.toFinset
  let G:=Q.filter (fun y => markedAt T w i.castSucc lo hi y)
  let D:=Q.filter (fun y => ¬markedAt T w i.castSucc lo hi y)
  have shape (y) (ym:y∈Q) : y∈singleKeys m ∧ (fiber f (f y) spine).card≤K := by
    obtain ⟨ys,thin⟩:=List.mem_filter.mp (List.mem_toFinset.mp ym)
    exact ⟨ys,of_decide_eq_true thin⟩
  have seen (y) (ym:y∈Q) : y∈xs := eq ▸ (single_sublist m).subset (shape y ym).1
  have out : w i<lo ∨ hi<w i := .inr right
  have nodup: (contacts m).Nodup := eq ▸ hits_nodup (seq_bst bst _ _) out bounds
  have keys : Q.card=singles.length:=List.toFinset_card_of_nodup (((single_sublist m).nodup nodup).filter _)
  have good := active_marked_singles w bst has distinct i out G
    (fun y h => seen y (mem_filter.mp h).1)
    (fun y h => active y (seen y (mem_filter.mp h).1))
    (fun _ h => (mem_filter.mp h).2)
    (fun y h => tapeEq ▸ mem_singleKeys.mp (shape y (mem_filter.mp h).1).1)
    (localReceipts T w i lo hi)
    (fun y h r => mem_inter.mpr ⟨List.mem_toFinset.mpr (seen y (mem_filter.mp h).1),r⟩)
  have gEmpty : xs=[] → G.card=0 := by
    intro empty
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun y h => by simpa [empty] using seen y (mem_filter.mp h).1)
  have gCost : G.card≤3*positive T w i lo hi + (localReceipts T w i lo hi).card := by
    change G.card≤3*(if xs=[] then 0 else 1)+_
    split
    next h => rw [gEmpty h]; exact Nat.zero_le _
    next _ => simpa using good
  have ds : D ⊆ un := by
    intro y yh
    obtain ⟨ym,nm⟩:=mem_filter.mp yh
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,nm⟩
    exact (prefix_from_right tree (seq_bst bst _ _) right bounds).subset (seen y ym)
  have old : un ⊆ spine := filter_subset .. 
  have sub : later ⊆ (un \ D) ∪ endpointSet xs := by
    intro y yh
    rcases mem_union.mp (bad_after w bst has bounds i right yh) with u|endpt
    · obtain ⟨a,b⟩:=mem_sdiff.mp u
      exact mem_union_left _ (mem_sdiff.mpr ⟨a,fun h => b (List.mem_toFinset.mpr (seen y (mem_filter.mp h).1))⟩)
    · exact mem_union_right _ endpt
  have unbill := thin_drop_with_ends (f:=f) (C:=C) (K:=K) sub ds
    (fun y h => cover y (seen y (mem_filter.mp h).1))
    (fun y h => (card_le_card (filter_subset_filter _ old)).trans (shape y (mem_filter.mp h).1).2)
  have ends := endpoints_le xs
  have endsCost : (endpointSet xs).card≤2*positive T w i lo hi := by
    change (endpointSet xs).card≤2*(if xs=[] then 0 else 1)
    split <;> simp_all
  have partition : G.card+D.card=Q.card := card_filter_add_card_filter_not ..
  let h := (heavy f K spine xs.toFinset).card
  let v := xs.length
  let pos := positive T w i lo hi
  let P := (localReceipts T w i lo hi).card
  have unscaled :
      price f K spine xs + reserve f C K T w i.succ lo hi ≤
      reserve f C K T w i.castSucc lo hi + 5*pos + P + 2*h := by
    unfold reserve
    rw [splaySeq_succ]
    change (thinList f K spine xs).length + h +
      (2*mass f C K (farSet (clip lo hi (splay tree (w i)))) + mass f C K later) ≤
      2*mass f C K spine + mass f C K un + 5*pos + P + 2*h
    change (thinList f K spine xs).length + 2*mass f C K (farSet (clip lo hi (splay tree (w i)))) ≤
      2*mass f C K spine + singles.length + h at pair
    change G.card≤3*pos+P at gCost
    change (endpointSet xs).card≤2*pos at endsCost
    omega
  change (K+1)*h ≤ v+(K+1)*pos at dense
  have a:=Nat.mul_le_mul_left (K+1) unscaled
  have b:=Nat.mul_le_mul_left 2 dense
  change (K+1)*(price f K spine xs + reserve f C K T w i.succ lo hi) ≤
    (K+1)*(reserve f C K T w i.castSucc lo hi + 7*pos + P) + 2*v
  nlinarith only [a,b]

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.far_row
