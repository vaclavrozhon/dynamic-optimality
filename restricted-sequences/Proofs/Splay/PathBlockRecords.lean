import Splay.SearchSkeleton

/-! Literal upper-record searches in a fixed dictionary. More distant
all-right frames do not change the splayed root's right subtree. -/
namespace DequeSplay.StaticPath.Blocks
open BinaryTree SplayTree

variable {α : Type}

def rightSide : BinaryTree α→BinaryTree α
  | .nil => .nil
  | .node _ _ r => r

def lastGap : BinaryTree α→BinaryTree α→BinaryTree α
  | .nil,F => F
  | .node k L R,F => .node k L (lastGap R F)

abbrev OuterRight (fs : List (Frame α)) := ∀f∈fs,f.dir=.R

private theorem all_right_result (fs : List (Frame α)) (allR : OuterRight fs)
    (x : α) (l r : BinaryTree α) : rightSide (splayUp (.node x l r) fs)=r := by
  induction fs using List.twoStepInduction generalizing l r with
  | nil => rfl
  | singleton f =>
    rcases f with ⟨d,k,s⟩
    have h := allR ⟨d,k,s⟩ (by simp)
    cases d <;> simp_all [splayUp,Dir.bringUp,Frame.attach,rotateLeft,rightSide]
  | cons_cons f g fs ih =>
    rcases f with ⟨d,k,s⟩; rcases g with ⟨e,b,u⟩
    have dir : d=.R := allR ⟨d,k,s⟩ (by simp)
    have dir' : e=.R := allR ⟨e,b,u⟩ (by simp)
    subst d; subst e
    exact ih (fun w m=>allR w (by simp [m])) _ _

theorem right_side_append (fs extra : List (Frame α)) (allR : OuterRight extra)
    (x : α) (l r : BinaryTree α) :
    rightSide (splayUp (.node x l r) (fs++extra))=rightSide (splayUp (.node x l r) fs) := by
  induction fs using List.twoStepInduction generalizing l r with
  | nil => exact all_right_result extra allR x l r
  | singleton f =>
    cases extra with
    | nil => rfl
    | cons g rest =>
      rcases f with ⟨d,k,s⟩; rcases g with ⟨e,b,u⟩
      have dir : e=.R := allR ⟨e,b,u⟩ List.mem_cons_self
      subst e
      have tail : OuterRight rest := fun a ha=>allR _ (by simp [ha])
      cases d <;> simp only [List.singleton_append,splayUp,Dir.bringUp,Frame.attach,rotateRight,
        rotateLeft,applyChild,reduceCtorEq,↓reduceIte,rightSide] <;>
        exact all_right_result rest tail x _ _
  | cons_cons f g fs ih =>
    rcases f with ⟨d,k,s⟩;rcases g with ⟨e,b,u⟩
    cases d <;> cases e <;>
      simp only [List.cons_append,splayUp,Dir.bringUp,Frame.attach,rotateRight,
        rotateLeft,applyChild,reduceCtorEq,↓reduceIte] <;> apply ih

theorem descent_high [LinearOrder α] (A F : BinaryTree α) (x : α)
    (high : ∀k∈A,k<x) :
    ∃ es : List (Frame α),OuterRight es ∧
      descend (lastGap A F) x=((descend F x).1,(descend F x).2++es) := by
  induction A with
  | nil => exact ⟨[],by simp [OuterRight],by simp [lastGap]⟩
  | node k L R _ ih =>
    obtain ⟨es,allR,same⟩ := ih (fun y hy=>high y (.right hy))
    refine ⟨es++[⟨.R,k,L⟩],?_,?_⟩
    · intro f m; rcases List.mem_append.mp m with a|a
      · exact allR f a
      · simpa using congrArg Frame.dir (List.mem_singleton.mp a)
    · have kx:=high k .here
      rw [lastGap,descend_node_gt kx,same]
      simp

theorem right_side_high [LinearOrder α] (A F : BinaryTree α) {x : α}
    (high : ∀k∈A,k<x) (ord : F.IsBST) (key : x∈F) :
    rightSide (splay (lastGap A F) x)=rightSide (splay F x) := by
  obtain ⟨es,allR,same⟩:=descent_high A F x high
  obtain ⟨l,r,found⟩:=descend_contains' F x ord key
  cases h : descend F x with
  | mk tree fs =>
    rw [h] at found same
    change tree=_ at found
    subst tree
    unfold splay
    rw [same,h]
    exact right_side_append fs es allR x l r

end DequeSplay.StaticPath.Blocks
