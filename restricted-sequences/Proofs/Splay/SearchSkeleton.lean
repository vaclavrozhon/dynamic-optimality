import AlgoLib.DataStructures.SplayTree.Correctness
import Mathlib.Data.List.Forall2
import Mathlib.Tactic

/-! Replacing missing subtrees by arbitrary opaque BSTs preserves an
ordinary successful search's true descent frames and propagates through
every bottom-up rotation. -/
namespace SplaySearch
open BinaryTree SplayTree
variable {α : Type}

inductive Skeleton : BinaryTree α → BinaryTree α → Prop
  | empty (tree) : Skeleton .nil tree
  | node {a A b B : BinaryTree α} {x : α} :
      Skeleton a A → Skeleton b B → Skeleton (.node x a b) (.node x A B)

namespace Skeleton
theorem identity (t : BinaryTree α) : Skeleton t t := by
  induction t with
  | nil => exact .empty _
  | node _ _ _ hl hr => exact .node hl hr

inductive FrameRel : Frame α → Frame α → Prop
  | kept (d : Dir) (x : α) {a A : BinaryTree α} (h : Skeleton a A) :
      FrameRel ⟨d,x,a⟩ ⟨d,x,A⟩

private theorem descend_go [LinearOrder α] {t T : BinaryTree α} (h : Skeleton t T) (x : α)
    {p P : List (Frame α)} (frames : List.Forall₂ FrameRel p P)
    (found : (descend.go x t p).1≠.nil) :
    Skeleton (descend.go x t p).1 (descend.go x T P).1 ∧
      List.Forall₂ FrameRel (descend.go x t p).2 (descend.go x T P).2 := by
  induction h generalizing p P with
  | empty => simp [descend.go] at found
  | @node a A b B k la rb il ir =>
    by_cases eq : x=k
    · simpa [descend.go,eq] using And.intro (Skeleton.node la rb : Skeleton (.node k a b) (.node k A B)) frames
    · by_cases lt : x<k
      · simpa only [descend.go,eq,lt,↓reduceIte] using
          il (List.Forall₂.cons (.kept .L k rb) frames) (by simpa only [descend.go,eq,lt,↓reduceIte] using found)
      · simpa only [descend.go,eq,lt,↓reduceIte] using
          ir (List.Forall₂.cons (.kept .R k la) frames) (by simpa only [descend.go,eq,lt,↓reduceIte] using found)

theorem descent [LinearOrder α] {t T : BinaryTree α} (h : Skeleton t T)
    {x : α} (o : t.IsBST) (requested : x∈t) :
    Skeleton (descend t x).1 (descend T x).1 ∧
      List.Forall₂ FrameRel (descend t x).2 (descend T x).2 := by
  obtain ⟨l,r,eq⟩:=descend_contains' t x o requested
  exact descend_go h x .nil (by change (descend t x).1≠.nil;rw [eq];simp)

private theorem rebuild {t T : BinaryTree α} {p P : List (Frame α)}
    (h : Skeleton t T) (nonempty : t≠.nil) (frames : List.Forall₂ FrameRel p P) :
    Skeleton (splayUp t p) (splayUp T P) := by
  induction p using List.twoStepInduction generalizing t T P with
  | nil => cases frames;exact h
  | singleton f =>
    cases frames with | cons fr rs =>
    cases rs
    cases h with
    | empty => contradiction
    | node la rb =>
      cases fr with | kept d x sib =>
      cases d <;> simp only [splayUp,Frame.attach,Dir.bringUp,rotateLeft,rotateRight] <;>
        solve_by_elim [Skeleton.node]
  | cons_cons f g fs ih =>
    cases frames with | cons fr rs =>
    cases rs with | cons gr rest =>
    cases h with
    | empty => contradiction
    | node la rb =>
      cases fr with | kept d x sib =>
      cases gr with | kept e y uncle =>
      cases d <;> cases e <;>
        simp only [splayUp,Frame.attach,Dir.bringUp,rotateLeft,rotateRight,applyChild,↓reduceIte,reduceCtorEq] <;>
        apply ih <;> first | assumption | solve_by_elim (maxDepth := 8) [Skeleton.node] | simp

theorem search [LinearOrder α] {t T : BinaryTree α} (h : Skeleton t T)
    {x : α} (o : t.IsBST) (requested : x∈t) :
    (descend t x).2.length=(descend T x).2.length ∧ Skeleton (splay t x) (splay T x) := by
  obtain ⟨nodes,frames⟩:=h.descent o requested
  refine ⟨frames.length_eq,?_⟩
  obtain ⟨l,r,eq⟩:=descend_contains' t x o requested
  generalize small : descend t x=part at *
  obtain ⟨f,path⟩:=part
  generalize full : descend T x=part at *
  obtain ⟨F,bigpath⟩:=part
  change f=.node x l r at eq
  subst f
  change Skeleton (.node x l r) F at nodes
  cases nodes with | node left right =>
  simp only [splay,small,full]
  exact rebuild (.node left right) (by simp) frames

end Skeleton
end SplaySearch
