import Splay.PathBlockRecords

/-! Literal lower searches in a fixed dictionary. More distant
all-left frames do not change the splayed root's left subtree. -/
namespace DequeSplay.StaticPath.Blocks
open BinaryTree SplayTree

variable {α : Type}

def leftSide : BinaryTree α→BinaryTree α
  | .nil => .nil
  | .node _ l _ => l

def firstGap : BinaryTree α→BinaryTree α→BinaryTree α
  | .nil,F => F
  | .node k L R,F => .node k (firstGap L F) R

abbrev OuterLeft (fs : List (Frame α)) := ∀f∈fs,f.dir=.L

private theorem all_left_result (fs : List (Frame α)) (allL : OuterLeft fs)
    (x : α) (l r : BinaryTree α) : leftSide (splayUp (.node x l r) fs)=l := by
  induction fs using List.twoStepInduction generalizing l r with
  | nil => rfl
  | singleton f =>
    rcases f with ⟨d,k,s⟩
    have h := allL ⟨d,k,s⟩ (by simp)
    cases d <;> simp_all [splayUp,Dir.bringUp,Frame.attach,rotateRight,leftSide]
  | cons_cons f g fs ih =>
    rcases f with ⟨d,k,s⟩; rcases g with ⟨e,b,u⟩
    have dir : d=.L := allL ⟨d,k,s⟩ (by simp)
    have dir' : e=.L := allL ⟨e,b,u⟩ (by simp)
    subst d; subst e
    exact ih (fun w m=>allL w (by simp [m])) _ _

theorem left_side_append (fs extra : List (Frame α)) (allL : OuterLeft extra)
    (x : α) (l r : BinaryTree α) :
    leftSide (splayUp (.node x l r) (fs++extra))=leftSide (splayUp (.node x l r) fs) := by
  induction fs using List.twoStepInduction generalizing l r with
  | nil => exact all_left_result extra allL x l r
  | singleton f =>
    cases extra with
    | nil => rfl
    | cons g rest =>
      rcases f with ⟨d,k,s⟩; rcases g with ⟨e,b,u⟩
      have dir : e=.L := allL ⟨e,b,u⟩ List.mem_cons_self
      subst e
      have tail : OuterLeft rest := fun a ha=>allL _ (by simp [ha])
      cases d <;> simp only [List.singleton_append,splayUp,Dir.bringUp,Frame.attach,rotateRight,
        rotateLeft,applyChild,reduceCtorEq,↓reduceIte,leftSide] <;>
        exact all_left_result rest tail x _ _
  | cons_cons f g fs ih =>
    rcases f with ⟨d,k,s⟩;rcases g with ⟨e,b,u⟩
    cases d <;> cases e <;>
      simp only [List.cons_append,splayUp,Dir.bringUp,Frame.attach,rotateRight,
        rotateLeft,applyChild,reduceCtorEq,↓reduceIte] <;> apply ih

theorem descent_low [LinearOrder α] (A F : BinaryTree α) (x : α)
    (high : ∀k∈A,x<k) :
    ∃ es : List (Frame α),OuterLeft es ∧
      descend (firstGap A F) x=((descend F x).1,(descend F x).2++es) := by
  induction A with
  | nil => exact ⟨[],by simp [OuterLeft],by simp [firstGap]⟩
  | node k L R ih _ =>
    obtain ⟨es,allL,same⟩ := ih (fun y hy=>high y (.left hy))
    refine ⟨es++[⟨.L,k,R⟩],?_,?_⟩
    · intro f m; rcases List.mem_append.mp m with a|a
      · exact allL f a
      · simpa using congrArg Frame.dir (List.mem_singleton.mp a)
    · have kx:=high k .here
      rw [firstGap,descend_node_lt kx,same]
      simp

theorem left_side_low [LinearOrder α] (A F : BinaryTree α) {x : α}
    (high : ∀k∈A,x<k) (ord : F.IsBST) (key : x∈F) :
    leftSide (splay (firstGap A F) x)=leftSide (splay F x) := by
  obtain ⟨es,allL,same⟩:=descent_low A F x high
  obtain ⟨l,r,found⟩:=descend_contains' F x ord key
  cases h : descend F x with
  | mk tree fs =>
    rw [h] at found same
    change tree=_ at found
    subst tree
    unfold splay
    rw [same,h]
    exact left_side_append fs es allL x l r

end DequeSplay.StaticPath.Blocks
