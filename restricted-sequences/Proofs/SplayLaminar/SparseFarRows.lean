import SplayLaminar.LeftProper
import SplayTraversal.SparseSingleton

/-! Both far contour reserves on actual, nonexhaustive Splay histories.
A qualifying key lies in the current query cell and may stay unqueried. -/
namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

theorem sparse_far_row {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T)
    (distinct : Function.Injective w) (bounds : lo≤hi) (i : Fin m) (right : hi<w i)
    (future : ∀y∈rowHits T w i lo hi,InComponent w i y) :
    (rowHits T w i lo hi).length+farReserve T w i.succ lo hi ≤ farReserve T w i.castSucc lo hi+
      7*positive T w i lo hi+(localReceipts T w i lo hi).card := by
  classical
  have out : w i<lo ∨ hi<w i := .inr right
  let tree:=splaySeq T w i.castSucc
  let xs:=rowHits T w i lo hi
  obtain ⟨mch,pre,post,inner,letters⟩:=genuine_tape_right tree (seq_bst bst _ _) (seq_member (has i) _ _) right bounds
  change contacts mch=xs at letters
  have uniq : (contacts mch).Nodup := letters ▸ hits_nodup (seq_bst bst _ _) out bounds
  have total:=pair_count mch
  have releases:=drops_length mch
  rw [pre,post] at releases
  have heat:=far_bad_step w bst has bounds i right
  let S:=(singleKeys mch).toFinset
  have nS : S.card=(singleKeys mch).length := List.toFinset_card_of_nodup ((single_sublist mch).nodup uniq)
  let G:=S.filter fun y=>markedAt T w i.castSucc lo hi y
  have sh : ∀y∈S,y∈xs := by
    intro y mem
    rw [←letters]; exact (single_sublist mch).subset (List.mem_toFinset.mp mem)
  have gm : ∀y∈G,y∈S := fun _ hy=>(Finset.mem_filter.mp hy).1
  have good := active_marked_singles w bst has distinct i out G (fun _ h=>sh _ (gm _ h))
    (fun _ h=>future _ (sh _ (gm _ h))) (fun _ h=>(Finset.mem_filter.mp h).2)
    (fun _ h=>inner ▸ (mem_singleKeys.mp (List.mem_toFinset.mp (gm _ h)))) (localReceipts T w i lo hi) (by
      intro y hy hist
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (sh _ (gm _ hy)),hist⟩)
  have badsubset : S.filter (fun y=>¬markedAt T w i.castSucc lo hi y)⊆unmarkedFar T w i.castSucc lo hi∩xs.toFinset := by
    intro y failed
    have ⟨s,no⟩:=Finset.mem_filter.mp failed
    have p:=sh _ s
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((prefix_from_right _ (seq_bst bst _ _) right bounds).subset p),no⟩,List.mem_toFinset.mpr p⟩
  have nB:=Finset.card_le_card badsubset
  have partition:=Finset.card_filter_add_card_filter_not (s:=S) (p:=fun y=>markedAt T w i.castSucc lo hi y)
  change G.card+_=S.card at partition
  change xs.length+_≤_
  unfold farReserve
  rw [splaySeq_succ]
  change xs.length+(2*(rightSpine (clip lo hi (splay tree (w i)))).length+_) ≤ 2*(rightSpine (clip lo hi tree)).length+_+_+_
  change (unmarkedFar T w i.castSucc lo hi ∩ xs.toFinset).card+_ ≤ _+2*positive T w i lo hi at heat
  rw [letters] at total
  by_cases empty:xs=[]
  · have pos:positive T w i lo hi=0 := by exact ite_eq_left empty
    have no:(singleKeys mch).length=0 := by rw [empty, List.length_nil] at total;omega
    simp only [pos,empty,List.length_nil] at heat releases ⊢
    omega
  · have pos:positive T w i lo hi=1 := by exact ite_eq_right empty
    simp only [pos] at heat releases ⊢
    omega


theorem sparse_left_far_row {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T)
    (distinct : Function.Injective w) (bounds : lo≤hi) (i : Fin m) (left : w i<lo)
    (future : ∀y∈rowHits T w i lo hi,InComponent w i y) :
    (rowHits T w i lo hi).length+leftFarReserve T w i.succ lo hi ≤ leftFarReserve T w i.castSucc lo hi+
      7*positive T w i lo hi+(localReceipts T w i lo hi).card := by
  classical
  have out : w i<lo ∨ hi<w i := .inl left
  let tree:=splaySeq T w i.castSucc
  let xs:=rowHits T w i lo hi
  obtain ⟨mch,pre,post,inner,letters⟩:=genuine_tape_left tree (seq_bst bst _ _) (seq_member (has i) _ _) left bounds
  change contacts mch=xs at letters
  have uniq : (contacts mch).Nodup := letters ▸ hits_nodup (seq_bst bst _ _) out bounds
  have total:=pair_count mch
  have releases:=drops_length mch
  rw [pre,post] at releases
  have heat:=left_bad_step w bst has bounds i left
  let S:=(singleKeys mch).toFinset
  have nS : S.card=(singleKeys mch).length := List.toFinset_card_of_nodup ((single_sublist mch).nodup uniq)
  let G:=S.filter fun y=>markedAt T w i.castSucc lo hi y
  have sh : ∀y∈S,y∈xs := by
    intro y mem
    rw [←letters]; exact (single_sublist mch).subset (List.mem_toFinset.mp mem)
  have gm : ∀y∈G,y∈S := fun _ hy=>(Finset.mem_filter.mp hy).1
  have good := active_marked_singles w bst has distinct i out G (fun _ h=>sh _ (gm _ h))
    (fun _ h=>future _ (sh _ (gm _ h))) (fun _ h=>(Finset.mem_filter.mp h).2)
    (fun _ h=>inner ▸ (mem_singleKeys.mp (List.mem_toFinset.mp (gm _ h)))) (localReceipts T w i lo hi) (by
      intro y hy hist
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (sh _ (gm _ hy)),hist⟩)
  have badsubset : S.filter (fun y=>¬markedAt T w i.castSucc lo hi y)⊆unmarkedLeftFar T w i.castSucc lo hi∩xs.toFinset := by
    intro y failed
    have ⟨s,no⟩:=Finset.mem_filter.mp failed
    have p:=sh _ s
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_leftFarSet.mpr ((prefix_from_left _ (seq_bst bst _ _) left bounds).subset p),no⟩,List.mem_toFinset.mpr p⟩
  have nB:=Finset.card_le_card badsubset
  have partition:=Finset.card_filter_add_card_filter_not (s:=S) (p:=fun y=>markedAt T w i.castSucc lo hi y)
  change G.card+_=S.card at partition
  change xs.length+_≤_
  unfold leftFarReserve
  rw [splaySeq_succ]
  change xs.length+(2*(rightSpine (reverseTree (clip lo hi (splay tree (w i))))).length+_) ≤ 2*(rightSpine (reverseTree (clip lo hi tree))).length+_+_+_
  change (unmarkedLeftFar T w i.castSucc lo hi ∩ xs.toFinset).card+_ ≤ _+2*positive T w i lo hi at heat
  rw [letters] at total
  by_cases empty:xs=[]
  · have pos:positive T w i lo hi=0 := by exact ite_eq_left empty
    have no:(singleKeys mch).length=0 := by rw [empty, List.length_nil] at total;omega
    simp only [pos,empty,List.length_nil] at heat releases ⊢
    omega
  · have pos:positive T w i lo hi=1 := by exact ite_eq_right empty
    simp only [pos] at heat releases ⊢
    omega

#print axioms sparse_far_row
#print axioms sparse_left_far_row
end
end SplayLaminar.Arm
