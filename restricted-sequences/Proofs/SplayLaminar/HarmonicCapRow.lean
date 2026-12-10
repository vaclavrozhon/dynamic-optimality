import SplayLaminar.CappedRow

/-! Each static cap pays its marked real physical FAR losers and true
singletons, before any charge for unmarked winning colors. -/
namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.RightCompiler Finset Classical
noncomputable section

theorem actual_loss_charge (f : Nat→Nat) (C : Finset Nat) (K : Nat)
    (m : Matching) (ord : m.before.Ordered) (cover : ∀x∈contacts m,f x∈C) :
    (thinList f K (farSet m.before) (lost m)).length + mass f C K (farSet m.after) ≤
      mass f C K (farSet m.before) := by
  let S := farSet m.before
  let thin := light f K S
  let D := ((lost m).filter (thin ∘ f)).toFinset
  have perm : (lost m ++ rightSpine m.after).Perm (rightSpine m.before) := by
    rw [contour_after, contour_before, ← List.append_assoc]
    exact (loss_partition m).append_right _
  have ordered := (spine_order m.before ord).2
  have nd := List.nodup_append.mp (perm.nodup_iff.mpr (ordered.imp Nat.ne_of_lt))
  have lostSeen (x) (xm:x∈lost m) : x∈contacts m :=
    (loss_partition m).mem_iff.mp (List.mem_append_left _ xm)
  have dMem {x} (xm:x∈D) : x∈lost m ∧ thin (f x)=true :=
    List.mem_filter.mp (List.mem_toFinset.mp xm)
  have sub : farSet m.after ⊆ S \ D := by
    intro x xm
    refine mem_sdiff.mpr ⟨far_sub m xm,?_⟩
    intro xd
    exact nd.2.2 x (dMem xd).1 x (List.mem_toFinset.mp xm) rfl
  have small := thin_drop (f:=f) (C:=C) (K:=K) sub (fun x h =>
    List.mem_toFinset.mpr (perm.mem_iff.mp (List.mem_append_left _ (dMem h).1)))
    (fun x h => cover x (lostSeen x (dMem h).1))
    (fun x h => of_decide_eq_true (dMem h).2)
  have dSize : D.card=((lost m).filter (thin ∘ f)).length :=
    List.toFinset_card_of_nodup (nd.1.filter _)
  simpa only [dSize,thinList,thin,S] using small

theorem marked_far_row (f : Nat→Nat) (C : Finset Nat) (K : Nat)
    {n lo hi : Nat} {T : BinaryTree Nat} (w : Fin n→Nat) (bst:T.IsBST)
    (has:∀i,w i∈T) (distinct:Function.Injective w) (bounds:lo≤hi) (i:Fin n)
    (right:hi<w i) (active:∀y∈rowHits T w i lo hi,InComponent w i y)
    (cover:∀y∈rowHits T w i lo hi,f y∈C) (m:Matching)
    (bf:m.before=clip lo hi (splaySeq T w i.castSucc))
    (af:m.after=clip lo hi (splay (splaySeq T w i.castSucc) (w i)))
    (tapeEq:tape m=frameTape lo hi (descend (splaySeq T w i.castSucc) (w i)).2)
    (eq:contacts m=rowHits T w i lo hi) :
    (thinList f K (farSet m.before) (lost m)).length +
      (thinList f K (farSet m.before) (singleKeys m)).length + reserve f C K T w i.succ lo hi ≤
      reserve f C K T w i.castSucc lo hi+5*positive T w i lo hi+(localReceipts T w i lo hi).card := by
  classical
  let tree:=splaySeq T w i.castSucc
  let xs:=rowHits T w i lo hi
  let spine:=farSet (clip lo hi tree)
  let un:=unmarkedFar T w i.castSucc lo hi
  let later:=unmarkedFar T w i.succ lo hi
  change contacts m=xs at eq
  have ord : m.before.Ordered := bf ▸ clip_order _ _ _ (seq_bst bst _ _)
  have payL:=actual_loss_charge f C K m ord (eq ▸ cover)
  rw [bf,af] at payL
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

  have pair := payL
  unfold reserve
  rw [splaySeq_succ,bf]
  change (thinList f K spine (lost m)).length + singles.length +
    (2*mass f C K (farSet (clip lo hi (splay tree (w i))))+mass f C K later) ≤
    2*mass f C K spine+mass f C K un + 5*positive T w i lo hi+(localReceipts T w i lo hi).card
  change (thinList f K spine (lost m)).length + mass f C K (farSet (clip lo hi (splay tree (w i)))) ≤ mass f C K spine at pair
  omega

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.marked_far_row
