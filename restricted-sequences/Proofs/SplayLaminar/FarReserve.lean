import SplayLaminar.ArmContour
import SplayTraversal.FringeSingleRow
import Mathlib.Tactic

/-! Potential on only the far spine of a physical interval. The
threshold for calling an earlier true marker external may increase
as already served names are retired; earlier certificates survive. -/
namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.RightCompiler Finset Classical
noncomputable section

def farSet (t : Tree) := (rightSpine t).toFinset

def unmarkedFar {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (t : Fin (m+1)) (lo hi : Nat) :=
  (farSet (clip lo hi (splaySeq T w t))).filter (fun y=>¬markedAt T w t lo hi y)

def farReserve {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (t : Fin (m+1)) (lo hi : Nat) :=
  2*(rightSpine (clip lo hi (splaySeq T w t))).length+(unmarkedFar T w t lo hi).card

theorem mark_weaken {m l u r y : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (t : Fin (m+1))
    (lu : l≤u) (old : markedAt T w t l r y) : markedAt T w t u r y := by
  obtain ⟨v,vt,side,save⟩ := old
  exact ⟨v,vt,side.imp (fun low=>low.trans_le lu) id,save⟩

theorem far_sub (m : Matching) : farSet m.after⊆farSet m.before := by
  have subset {k : Nat} (mem : k∈winners m) : k∈contacts m := by
    induction m with
    | done => simp [winners] at mem
    | single a A m ih =>
      rcases List.mem_cons.1 mem with rfl|km
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih km)
    | pair a A b B m ih =>
      apply List.mem_cons_of_mem
      rcases List.mem_cons.1 mem with rfl|km
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih km)
  intro y ym
  simp only [farSet,contour_after,contour_before,List.mem_toFinset,List.mem_append] at ym ⊢
  exact ym.imp subset id

theorem passive_reserve {m l u r : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (t : Fin (m+1)) (lu : l≤u) :
    farReserve T w t u r ≤ farReserve T w t l r := by
  have sub := passive_contour (splaySeq T w t) (r:=r) lu
  have bs : unmarkedFar T w t u r⊆unmarkedFar T w t l r := by
    intro y ym
    obtain ⟨cont,no⟩ := mem_filter.1 ym
    exact mem_filter.2 ⟨List.mem_toFinset.2 (sub.subset (List.mem_toFinset.1 cont)),fun yes=>no (mark_weaken T w t lu yes)⟩
  unfold farReserve
  have drop := sub.length_le
  have weak := card_le_card bs
  omega

theorem far_bad_step {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (bounds : lo≤hi) (i : Fin m) (out : hi<w i) :
    (unmarkedFar T w i.castSucc lo hi ∩ (rowHits T w i lo hi).toFinset).card+
      (unmarkedFar T w i.succ lo hi).card ≤
      (unmarkedFar T w i.castSucc lo hi).card+2*positive T w i lo hi := by
  let xs := rowHits T w i lo hi
  let b0 := unmarkedFar T w i.castSucc lo hi
  let b1 := unmarkedFar T w i.succ lo hi
  let pre := splaySeq T w i.castSucc
  obtain ⟨mch,before,after,_,_⟩ := genuine_tape_right pre (seq_bst bst _ _) (seq_member (has i) _ _) out bounds
  have subset : b1⊆(b0\xs.toFinset)∪endpointSet xs := by
    intro y post
    obtain ⟨onSpine,no⟩ := mem_filter.1 post
    have atFar : y∈farSet (clip lo hi (splay pre (w i))) := by
      change y∈farSet (clip lo hi (splaySeq T w i.succ)) at onSpine
      rwa [splaySeq_succ] at onSpine
    have surf : OnSurface y (clip lo hi (splay pre (w i))) := .inl (List.mem_toFinset.1 atFar)
    by_cases seen : y∈xs
    · exact mem_union_right _ (mem_filter.2 ⟨List.mem_toFinset.2 seen,
        unmarked_survivor (seq_bst bst _ _) (seq_member (has i) _ _) (.inr out) bounds seen surf
          (fun mark=>no (now_mark w bst has (.inr out) mark))⟩)
    · have oldFar : y∈farSet (clip lo hi pre) := before ▸ far_sub mch (after ▸ atFar)
      refine mem_union_left _ (mem_sdiff.2 ⟨mem_filter.2 ⟨oldFar,?_⟩,fun ym=>seen (List.mem_toFinset.1 ym)⟩)
      intro mark
      apply no (carry_mark w bst has mark _)
      intro visit
      have within := clip_range lo hi _ y ((spine_members _).2 _ (List.mem_toFinset.1 atFar))
      exact seen (List.mem_filter.2 ⟨visit,by simpa [inRange] using within⟩)
  have afterN := (card_le_card subset).trans (card_union_le ..)
  have beforeN := card_sdiff_add_card_inter b0 xs.toFinset
  have ext := endpoints_le xs
  change (b0∩xs.toFinset).card+b1.card≤b0.card+2*(if xs=[] then 0 else 1)
  have eq : (if xs=[] then 0 else 2)=2*(if xs=[] then 0 else 1) := by split <;> rfl
  rw [←eq]
  omega

theorem far_row {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀q∈T,∃i,w i=q) (av : Avoid231 w)
    (distinct : Function.Injective w) (bounds : lo≤hi) (i : Fin m) (right : hi<w i)
    (future : ∀y∈rowHits T w i lo hi,∃d : Fin m,i < d ∧ w d=y) :
    (rowHits T w i lo hi).length+farReserve T w i.succ lo hi ≤ farReserve T w i.castSucc lo hi+
      7*positive T w i lo hi+(receiptKeys T w i lo hi).card := by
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
  have good := marked_singles_cost w bst has exhaustive av distinct i out G (fun _ h=>sh _ (gm _ h))
    (fun _ h=>future _ (sh _ (gm _ h))) (fun _ h=>(Finset.mem_filter.mp h).2)
    (fun _ h=>inner ▸ (mem_singleKeys.mp (List.mem_toFinset.mp (gm _ h)))) (receiptKeys T w i lo hi) (by
      intro y hy hist
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (sh _ (gm _ hy)),hist⟩)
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

#print axioms far_row
#print axioms far_bad_step
#print axioms passive_reserve
end
end SplayLaminar.Arm
