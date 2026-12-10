import Splay.PathFrameGroups

/-! Order reversal on the bounded natural labels of a fixed static dictionary.
The frame and rotation identities use the original bottom-up Splay operations. -/
namespace DequeSplay.StaticPath
open SplayTree

def invT (N : Nat) : BinaryTree Nat → BinaryTree Nat
  | .nil => .nil
  | .node k l r => .node (N-k) (invT N r) (invT N l)

def invFrame (N : Nat) (f : Frame Nat) : Frame Nat :=
  ⟨f.dir.flip, N-f.key, invT N f.sibling⟩

theorem inv_attach (N : Nat) (f : Frame Nat) (t : BinaryTree Nat) :
    invT N (f.attach t) = (invFrame N f).attach (invT N t) := by
  rcases f with ⟨_ | _,k,s⟩ <;> rfl

private theorem inv_bring (N : Nat) (d : Dir) (t : BinaryTree Nat) :
    invT N (d.bringUp t) = d.flip.bringUp (invT N t) := by
  cases d
  · rcases t with _ | ⟨k, _ | ⟨u,a,b⟩, r⟩ <;> rfl
  · rcases t with _ | ⟨k, l, _ | ⟨u,a,b⟩⟩ <;> rfl

private theorem inv_apply (N : Nat) (d e : Dir) (t : BinaryTree Nat) :
    invT N (applyChild d e.bringUp t) = applyChild d.flip e.flip.bringUp (invT N t) := by
  cases t with
  | nil => rfl
  | node k l r => cases d <;> simp [applyChild, Dir.flip, invT, inv_bring]

theorem inv_splayUp (N : Nat) (t : BinaryTree Nat) (fs : List (Frame Nat)) :
    invT N (splayUp t fs) = splayUp (invT N t) (fs.map (invFrame N)) := by
  induction fs using List.twoStepInduction generalizing t with
  | nil => rfl
  | singleton f =>
    change invT N (f.dir.bringUp (f.attach t)) = (invFrame N f).dir.bringUp _
    rw [inv_bring, inv_attach]
    rfl
  | cons_cons f g fs ih =>
    have flip : f.dir.flip = g.dir.flip ↔ f.dir = g.dir := by
      cases f.dir <;> cases g.dir <;> decide
    simp only [splayUp,List.map_cons,ih,invFrame,flip]
    split <;> simp only [inv_bring,inv_apply,inv_attach,invFrame]

private theorem inv_go (N x : Nat) (small : x≤N) (t : BinaryTree Nat)
    (bounded : ∀ k∈t, k≤N) (fs : List (Frame Nat)) :
    descend.go (N-x) (invT N t) (fs.map (invFrame N)) =
       (invT N (descend.go x t fs).1, (descend.go x t fs).2.map (invFrame N)) := by
  induction t generalizing fs with
  | nil => rfl
  | node k l r il ir =>
    have kN := bounded k .here
    have bl : ∀ z∈l, z≤N := fun z h=>bounded z (BinaryTree.mem_node_iff.mpr (.inr (.inl h)))
    have br : ∀ z∈r, z≤N := fun z h=>bounded z (BinaryTree.mem_node_iff.mpr (.inr (.inr h)))
    rcases Nat.lt_trichotomy x k with low | same | high
    · simp only [invT,descend.go,ite_eq_right (by omega : N-x≠N-k),
        ite_eq_right (by omega : ¬N-x<N-k),ite_eq_right (by omega : x≠k),ite_eq_left low]
      exact il bl (⟨.L,k,r⟩::fs)
    · subst k; simp [invT,descend.go]
    · simp only [invT,descend.go,ite_eq_right (by omega : N-x≠N-k),
        ite_eq_left (by omega : N-x<N-k),ite_eq_right (by omega : x≠k),ite_eq_right (by omega : ¬x<k)]
      exact ir br (⟨.R,k,l⟩::fs)

theorem inv_descend {N x : Nat} {t : BinaryTree Nat} (small : x≤N)
    (bounded : ∀ k∈t, k≤N) : descend (invT N t) (N-x) =
      (invT N (descend t x).1,(descend t x).2.map (invFrame N)) :=
  inv_go N x small t bounded []

theorem inv_splay {N x : Nat} {t : BinaryTree Nat} (small : x≤N)
    (bounded : ∀ k∈t, k≤N) : splay (invT N t) (N-x) = invT N (splay t x) := by
  simp only [splay, inv_descend small bounded]
  cases eq : descend t x with
  | mk c fs =>
    cases c with
    | nil => cases fs <;> simp [invT,inv_splayUp,inv_attach]
    | node k l r => simpa only [invT] using (inv_splayUp N (.node k l r) fs).symm

theorem inv_keys (N : Nat) (t : BinaryTree Nat) :
    (invT N t).toKeyList = t.toKeyList.reverse.map (N-·) := by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    simp [invT,BinaryTree.toKeyList,ihl,ihr,List.append_assoc]

theorem inv_bst {N : Nat} {t : BinaryTree Nat} (bst : t.IsBST)
    (bounded : ∀ k∈t,k≤N) : (invT N t).IsBST := by
  rw [IsBST_iff_toKeyList_sorted,inv_keys,List.pairwise_map,List.pairwise_reverse]
  apply (IsBST_iff_toKeyList_sorted _ |>.mp bst).imp_of_mem
  intro a b am bm ab
  have small := bounded b (BinaryTree.mem_iff_mem_toKeyList.mpr bm)
  omega

end DequeSplay.StaticPath
