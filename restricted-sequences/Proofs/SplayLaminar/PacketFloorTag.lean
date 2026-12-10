import SplayLaminar.PacketNeighbors

namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Arm.Capped SplayTraversal.Fringe SplayTraversal.Physical.GapHolder
open BinaryTree SplayTree Finset
noncomputable section

def Tag.drop (lo : Nat) : Tag → Tag
  | .external a=>if a<lo then .free else .external a
  | .internal=>.internal
  | .free=>.free

theorem Tag.drop_twice (s : Tag) {a b : Nat} (ab:a≤b) : (s.drop a).drop b=s.drop b := by
  cases s with
  | free | internal=>rfl
  | external c=>
    by_cases ca:c<a
    · have cb:=ca.trans_le ab
      simp [drop,ca,cb]
    · simp [drop,ca]

def current (f : Nat→Nat) (y : Nat) (t : Tree) := tag f y (smaller y none t)

theorem floor_owner {T : BinaryTree Nat} (bst:T.IsBST) {lo x y hi : Nat}
    (lx:lo≤x) (xy:x≤y) (yh:y≤hi) :
    smaller y none (clip x hi T)=
      (smaller y none (clip lo hi T)).filter (fun a=>decide (x≤a)) := by
  have b:=clip_holder bst (lx.trans xy) yh none (by simp)
  have e:=clip_holder bst xy yh none (by simp)
  change smaller y none (clip lo hi T)=_ at b
  change smaller y none (clip x hi T)=_ at e
  rw [b,e]
  cases w:whereLower y none T with
  | none=>rfl
  | some a=>
    change (if decide (x≤a ∧ a≤hi) then some a else none) =
      (if decide (lo≤a ∧ a≤hi) then some a else none).filter (fun z=>decide (x≤z))
    by_cases L:lo≤a <;> by_cases X:x≤a <;> by_cases H:a≤hi <;>
      simp only [L,X,H,true_and,false_and,and_true,and_false,decide_true,decide_false,
        Bool.true_eq,ite_true,ite_false,Bool.false_eq_true,Option.filter] <;> simp_all <;> omega

theorem floor_tag (f : Nat→Nat) {T : BinaryTree Nat} (bst:T.IsBST) {lo x y hi : Nat}
    (lx:lo≤x) (xy:x<y) (yh:y≤hi) (alive:y∈(clip lo hi T).inorder)
    (noSplit : ∀p∈(clip lo hi T).inorder,p<x→f p≠f y) :
    current f y (clip x hi T)=(current f y (clip lo hi T)).drop x := by
  unfold current
  rw [floor_owner bst lx xy.le yh]
  cases own:smaller y none (clip lo hi T) with
  | none=>rfl
  | some a=>
    by_cases kept:x≤a
    · by_cases same:f a=f y <;> simp [Option.filter,tag,Tag.drop,kept,not_lt_of_ge kept,same]
    · have small:a<x:=lt_of_not_ge kept
      have aHere:a∈(clip lo hi T).inorder:=by
        have edge:=stored (clip_order lo hi T bst) none alive
        rw [own] at edge
        obtain impossible|⟨v,vm,eq⟩:=(holder_origin _ _ _ _ edge).2
        · cases impossible
        · exact (Option.some.inj eq).symm ▸ vm
      have diff:=noSplit a aHere small
      simp [Option.filter,tag,Tag.drop,diff,kept,small]

#print axioms floor_owner
#print axioms floor_tag
end
end SplayLaminar.Packet
