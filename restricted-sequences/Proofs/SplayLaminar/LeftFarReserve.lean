import SplayLaminar.FarReserve
import Mathlib.Tactic

/-! Left exterior contacts with their genuine marks and historical partners.
The directed preorder hypothesis is always taken on the original word. -/
namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.RightCompiler Finset Classical
noncomputable section

def leftFarSet (t : Tree) := farSet (reverseTree t)

theorem mem_leftFarSet {y : Nat} {t : Tree} : y∈leftFarSet t ↔ y∈leftSpine t := by
  simp [leftFarSet,farSet]

def unmarkedLeftFar {n : Nat} (T : BinaryTree Nat) (w : Fin n→Nat) (i : Fin (n+1)) (lo hi : Nat) :=
  (leftFarSet (clip lo hi (splaySeq T w i))).filter (fun y=>¬markedAt T w i lo hi y)

def leftFarReserve {n : Nat} (T : BinaryTree Nat) (w : Fin n→Nat) (i : Fin (n+1)) (lo hi : Nat) :=
  2*(rightSpine (reverseTree (clip lo hi (splaySeq T w i)))).length+(unmarkedLeftFar T w i lo hi).card

theorem left_bad_step {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (bounds : lo≤hi) (i : Fin m) (out : w i<lo) :
    (unmarkedLeftFar T w i.castSucc lo hi ∩ (rowHits T w i lo hi).toFinset).card+
      (unmarkedLeftFar T w i.succ lo hi).card ≤
      (unmarkedLeftFar T w i.castSucc lo hi).card+2*positive T w i lo hi := by
  let xs := rowHits T w i lo hi
  let b0 := unmarkedLeftFar T w i.castSucc lo hi
  let b1 := unmarkedLeftFar T w i.succ lo hi
  let pre := splaySeq T w i.castSucc
  obtain ⟨mch,before,after,_,_⟩ := genuine_tape_left pre (seq_bst bst _ _) (seq_member (has i) _ _) out bounds
  have subset : b1⊆(b0\xs.toFinset)∪endpointSet xs := by
    intro y post
    obtain ⟨onSpine,no⟩ := mem_filter.1 post
    have atFar : y∈leftFarSet (clip lo hi (splay pre (w i))) := by
      change y∈leftFarSet (clip lo hi (splaySeq T w i.succ)) at onSpine
      rwa [splaySeq_succ] at onSpine
    have surf : OnSurface y (clip lo hi (splay pre (w i))) := .inr (mem_leftFarSet.mp atFar)
    by_cases seen : y∈xs
    · exact mem_union_right _ (mem_filter.2 ⟨List.mem_toFinset.2 seen,
        unmarked_survivor (seq_bst bst _ _) (seq_member (has i) _ _) (.inl out) bounds seen surf
          (fun mark=>no (now_mark w bst has (.inl out) mark))⟩)
    · have oldFar : y∈leftFarSet (clip lo hi pre)  := by
        change y∈farSet (reverseTree (clip lo hi pre))
        rw [←before]
        apply far_sub mch
        rw [after]
        exact atFar
      refine mem_union_left _ (mem_sdiff.2 ⟨mem_filter.2 ⟨oldFar,?_⟩,fun ym=>seen (List.mem_toFinset.1 ym)⟩)
      intro mark
      apply no (carry_mark w bst has mark _)
      intro visit
      have within := clip_range lo hi _ y ((spine_members _).1 _ (mem_leftFarSet.mp atFar))
      exact seen (List.mem_filter.2 ⟨visit,by simpa [inRange] using within⟩)
  have afterN := (card_le_card subset).trans (card_union_le ..)
  have beforeN := card_sdiff_add_card_inter b0 xs.toFinset
  have ext := endpoints_le xs
  change (b0∩xs.toFinset).card+b1.card≤b0.card+2*(if xs=[] then 0 else 1)
  have eq : (if xs=[] then 0 else 2)=2*(if xs=[] then 0 else 1) := by split <;> rfl
  rw [←eq]
  omega

theorem left_far_row {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀q∈T,∃i,w i=q) (av : Avoid231 w)
    (distinct : Function.Injective w) (bounds : lo≤hi) (i : Fin m) (left : w i<lo)
    (future : ∀y∈rowHits T w i lo hi,∃d : Fin m,i < d ∧ w d=y) :
    (rowHits T w i lo hi).length+leftFarReserve T w i.succ lo hi ≤ leftFarReserve T w i.castSucc lo hi+
      7*positive T w i lo hi+(receiptKeys T w i lo hi).card := by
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
  have good := marked_singles_cost w bst has exhaustive av distinct i out G (fun _ h=>sh _ (gm _ h))
    (fun _ h=>future _ (sh _ (gm _ h))) (fun _ h=>(Finset.mem_filter.mp h).2)
    (fun _ h=>inner ▸ (mem_singleKeys.mp (List.mem_toFinset.mp (gm _ h)))) (receiptKeys T w i lo hi) (by
      intro y hy hist
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (sh _ (gm _ hy)),hist⟩)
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

#print axioms left_far_row
end
end SplayLaminar.Arm
