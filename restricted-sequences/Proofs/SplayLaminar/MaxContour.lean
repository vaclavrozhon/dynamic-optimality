import SplayLaminar.OwnMaximum
import SplayLaminar.LeftFarReserve
import SplayLaminar.OwnReserve
import Mathlib.Tactic

/-! Transporting a single genuine maximum matching to original key names.
Only local ordered tree shapes are reflected. -/
namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.RootPreparation DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

def renameNear (f : Nat→Nat) : NearMatch→NearMatch
  | .source x R => .source (f x) (rename f R)
  | .single y Y m => .single (f y) (rename f Y) (renameNear f m)
  | .pair b B a A m => .pair (f b) (rename f B) (f a) (rename f A) (renameNear f m)

@[simp] theorem renameNear_before (f : Nat→Nat) (m : NearMatch) :
    (renameNear f m).before=rename f m.before := by
  induction m <;> simp_all [renameNear,NearMatch.before,rename]

@[simp] theorem renameNear_after (f : Nat→Nat) (m : NearMatch) :
    (renameNear f m).after=rename f m.after := by
  induction m <;> simp_all [renameNear,NearMatch.after,rename]

@[simp] theorem renameNear_keys (f : Nat→Nat) (m : NearMatch) :
    nearKeys (renameNear f m)=(nearKeys m).map f := by
  induction m <;> simp_all [renameNear,nearKeys]

@[simp] theorem rename_right_spine (f : Nat→Nat) (t : Tree) :
    SplayTraversal.Fringe.rightSpine (rename f t)=(SplayTraversal.Fringe.rightSpine t).map f := by
  induction t <;> simp_all [SplayTraversal.Fringe.rightSpine,rename]

theorem rename_reflect (N : Nat) (t : Tree) (b : ∀k∈t.inorder,k≤N) :
    rename (N-·) (reflect N t)=reverseTree t := by
  induction t with
  | nil => rfl
  | node k l r il ir =>
    have kN:=b k (by simp [Tree.inorder])
    have bl : ∀x∈l.inorder,x≤N := fun x h=>b _ (by simp [Tree.inorder,h])
    have br : ∀x∈r.inorder,x≤N := fun x h=>b _ (by simp [Tree.inorder,h])
    simp [rename,reflect,reverseTree,il bl,ir br,show N-(N-k)=k by omega]

theorem rename_touched {m : NearMatch} {N : Nat} (ordered : m.before.Ordered)
    (bound : ∀k∈m.before.inorder,k≤N) :
    (farSet (renameNear (N-·) m).after ∩ (nearKeys (renameNear (N-·) m)).toFinset).card≤2 := by
  let F:=farSet m.after ∩ (nearKeys m).toFinset
  have sub : farSet (renameNear (N-·) m).after ∩ (nearKeys (renameNear (N-·) m)).toFinset ⊆ F.image (N-·) := by
    intro y ys
    obtain ⟨right,met⟩:=mem_inter.1 ys
    simp only [farSet,renameNear_after,rename_right_spine,List.mem_toFinset,List.mem_map] at right
    simp only [renameNear_keys,List.mem_toFinset,List.mem_map] at met
    obtain ⟨u,um,ue⟩:=right
    obtain ⟨v,vm,ve⟩:=met
    have uN:=bound u (m.inorder ▸ List.mem_cons_of_mem _ ((spine_members _).2 _ um))
    have vN:=bound v (near_names m vm)
    have uv:u=v:= by omega
    exact mem_image.2 ⟨u,mem_inter.2 ⟨List.mem_toFinset.2 um,List.mem_toFinset.2 (uv ▸ vm)⟩,ue⟩
  exact (card_le_card sub).trans (card_image_le.trans (near_after_touched m ordered))

theorem own_right {x lo : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (has : x∈T)
    (le : lo≤x) : hitsIn lo x T x=SplayTraversal.Fringe.rightSpine (clip lo x T) := by
  induction T with
  | nil => exact False.elim (not_mem_nil _ has)
  | node k l r il ir =>
    rcases mem_node_iff.mp has with eq|hl|hr
    · subst k
      have empty : clip lo x r=.nil := by
        have all : ∀q∈r,x<q:=fun _ h=>gt_of_IsBST_right _ _ _ bst h
        clear bst has il ir l
        induction r with
        | nil => rfl
        | node q a b ia ib =>
          have gt:=all q .here
          have lower:¬q<lo:=by omega
          exact (by simpa [clip,lower,gt] using ia (fun u h=>all _ (mem_node_iff.2 (Or.inr (Or.inl h)))))
      simp [hitsIn,visited,clip,le.not_gt,empty,inRange,le,SplayTraversal.Fringe.rightSpine]
    · have lt:=lt_of_IsBST_left _ _ _ bst hl
      simpa [hitsIn,visited,lt.ne,lt,inRange,lt.not_ge,clip,show ¬k<lo by omega] using il (IsBST_left_of_IsBST bst) hl
    · have gt:=gt_of_IsBST_right _ _ _ bst hr
      have go:=ir (IsBST_right_of_IsBST bst) hr
      by_cases cap:lo≤k
      · simpa [hitsIn,visited,gt.ne',gt.not_gt,inRange,gt.le,cap,clip,gt,cap.not_gt,SplayTraversal.Fringe.rightSpine] using congrArg (List.cons k) go
      · simpa [hitsIn,visited,gt.ne',gt.not_gt,inRange,cap,clip,Nat.lt_of_not_ge cap] using go

theorem passive_upper_contour (T : BinaryTree Nat) {lo hi u : Nat} (within : u≤hi) (order : lo≤u) :
    (SplayTraversal.Fringe.leftSpine (clip lo u T)).Sublist (SplayTraversal.Fringe.leftSpine (clip lo hi T)) := by
  induction T with
  | nil => exact .slnil
  | node k L R il ir =>
    by_cases low : k<lo
    · simpa [clip,low] using ir
    by_cases high : hi<k
    · simpa [clip,low,high,within.trans_lt high] using il
    by_cases gone : u<k
    · simpa [clip,low,high,gone,SplayTraversal.Fringe.leftSpine] using il.cons k
    · simpa [clip,low,high,gone,SplayTraversal.Fringe.leftSpine] using il.cons_cons k

theorem mark_shrink_upper {m l h u y : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (t : Fin (m+1))
    (le : u≤h) (old : markedAt T w t l h y) : markedAt T w t l u y := by
  obtain ⟨v,vt,side,save⟩:=old
  exact ⟨v,vt,side.imp id (fun late=>le.trans_lt late),save⟩

theorem passive_upper_reserve {m l h u : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (t : Fin (m+1))
    (le : u≤h) (valid : l≤u) : leftFarReserve T w t l u ≤ leftFarReserve T w t l h := by
  have sub:=passive_upper_contour (splaySeq T w t) le valid
  have bs : unmarkedLeftFar T w t l u⊆unmarkedLeftFar T w t l h := by
    intro y ym
    obtain ⟨cont,no⟩:=mem_filter.1 ym
    exact mem_filter.2 ⟨mem_leftFarSet.2 (sub.subset (mem_leftFarSet.1 cont)),fun old=>no (mark_shrink_upper T w t le old)⟩
  unfold leftFarReserve
  simp only [right_reverse]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ sub.length_le) (card_le_card bs)

#print axioms rename_touched
#print axioms passive_upper_reserve
end
end SplayLaminar.Arm
