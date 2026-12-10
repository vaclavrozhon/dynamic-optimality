import SplayTraversal.ComponentFringe
import SplayTraversal.FringeSingleSpan

/-! The physical singleton-label certificate on a nonexhaustive true
execution. An unrequested name is allowed at every positive site. -/
namespace SplayTraversal.Fringe
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
noncomputable section

def localReceipts {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) (lo hi : Nat) :=
  (rowHits T w i lo hi).toFinset ∩ Gap.receiverSet T w i

theorem sparse_single_row {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T)
    (distinct : Function.Injective w) (bounds : lo≤hi) (i : Fin m) (out : w i<lo ∨ hi<w i)
    (future : ∀y∈rowHits T w i lo hi,InComponent w i y) :
    (rowHits T w i lo hi).length+reserve T w i.succ lo hi ≤ reserve T w i.castSucc lo hi+
      7*positive T w i lo hi+(localReceipts T w i lo hi).card := by
  classical
  let tree:=splaySeq T w i.castSucc
  let xs:=rowHits T w i lo hi
  obtain ⟨mch,pre,post,inner,letters⟩:=scene_match tree (seq_bst bst _ _) (seq_member (has i) _ _) out bounds
  change contacts mch=xs at letters
  have uniq : (contacts mch).Nodup := letters ▸ hits_nodup (seq_bst bst _ _) out bounds
  have total:=pair_count mch
  have releases:=releases_pairs mch
  rw [pre,post,eyes_sided,eyes_sided,letters] at releases
  have heat:=bad_step w bst has bounds i out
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
  have badsubset : S.filter (fun y=>¬markedAt T w i.castSucc lo hi y)⊆badSet T w i.castSucc lo hi∩xs.toFinset := by
    intro y failed
    have ⟨s,no⟩:=Finset.mem_filter.mp failed
    have p:=sh _ s
    exact Finset.mem_inter.mpr ⟨mem_bad.mpr ⟨visit_surface _ (seq_bst bst _ _) out bounds p,no⟩,List.mem_toFinset.mpr p⟩
  have nB:=Finset.card_le_card badsubset
  have partition:=Finset.card_filter_add_card_filter_not (s:=S) (p:=fun y=>markedAt T w i.castSucc lo hi y)
  change G.card+_=S.card at partition
  change xs.length+_≤_
  unfold reserve
  rw [splaySeq_succ]
  change xs.length+(2*eyes (clip lo hi (splay tree (w i)))+_) ≤ 2*eyes (clip lo hi tree)+_+_+_
  change (badSet T w i.castSucc lo hi ∩ xs.toFinset).card+_ ≤ _+2*positive T w i lo hi at heat
  rw [letters] at total
  by_cases empty:xs=[]
  · have pos:positive T w i lo hi=0 := by exact ite_eq_left empty
    have no:(singleKeys mch).length=0 := by rw [empty, List.length_nil] at total;omega
    simp only [pos,empty,↓reduceIte,List.length_nil] at heat releases ⊢
    omega
  · have pos:positive T w i lo hi=1 := by exact ite_eq_right empty
    simp only [pos,empty,↓reduceIte] at heat releases ⊢
    omega

theorem sparse_singleton_span {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T)
    (distinct : Function.Injective w) (bounds : lo≤hi)
    (a b : Fin (m+1)) (period : a ≤ b)
    (out : ∀i∈during a b,w i<lo ∨ hi<w i)
    (future : ∀i∈during a b,∀y∈rowHits T w i lo hi,InComponent w i y) :
    (∑i∈during a b,(rowHits T w i lo hi).length) ≤
       5*(T.toKeyList.filter (inRange lo hi)).length+
       7*(∑i∈during a b,positive T w i lo hi)+(∑i∈during a b,(localReceipts T w i lo hi).card) := by
  have sum:=time_telescope (fun i=>(rowHits T w i lo hi).length)
    (fun i=>7*positive T w i lo hi+(localReceipts T w i lo hi).card) (fun t=>reserve T w t lo hi) a b period
    (fun i hi'=>by simpa only [Nat.add_assoc] using sparse_single_row w bst has distinct bounds i (out i hi') (future i hi'))
  have start:=reserve_le T w bst a lo hi
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  omega


#print axioms sparse_singleton_span
end
end SplayTraversal.Fringe
