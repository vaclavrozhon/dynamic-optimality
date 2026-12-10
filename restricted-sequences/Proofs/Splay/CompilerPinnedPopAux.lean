module

public import Solution.BSTProjections
import all Solution.BSTProjections

/-! Expose the computational spine recurrence of the pinned public POP
cascade in a form consumable by the native-tree certificate. -/
@[expose] public section
namespace DequeSplay.PinnedSpine
open BinaryTree SplayTree Solution.BSTProjections

def descend : BinaryTree Nat → List (Nat×BinaryTree Nat) →
    BinaryTree Nat × List (Nat×BinaryTree Nat)
  | .nil, acc => (.nil,acc)
  | .node _ .nil r, acc => (r,acc)
  | .node x l@(.node ..) r, acc => descend l ((x,r)::acc)

def reassemble : BinaryTree Nat → List (Nat×BinaryTree Nat) → BinaryTree Nat
  | c, [] => c
  | c, [(x,X)] => .node x c X
  | c, (x,X)::(y,Y)::rest => reassemble (.node x c (.node y X Y)) rest

theorem min_nil (t : BinaryTree Nat) : t.minKey?=none ↔ t=.nil :=
  minKey?_eq_none_iff t

private theorem desc (t : BinaryTree Nat) (l : List (Nat×BinaryTree Nat)) :
    descend t l=descendLeft t l := by
  induction t generalizing l with
  | nil => simp [descend,descendLeft]
  | node x a b ih _ =>
    cases a with
    | nil => simp [descend,descendLeft]
    | node y L R => simpa [descend,descendLeft] using ih ((x,b)::l)

private theorem reasm (t : BinaryTree Nat) (l : List (Nat×BinaryTree Nat)) :
    reassemble t l = splayLeft t l := by
  match l with
  | [] => rfl
  | [(x,X)] => rfl
  | (x,X)::(y,Y)::rest => exact reasm (.node x t (.node y X Y)) rest

theorem pop (t : BinaryTree Nat) (valid : t.IsBST) :
    popCascade t=reassemble (descend t []).1 (descend t []).2 := by
  rw [desc,reasm]
  cases hm : t.minKey? with
  | none =>
    have eq := (min_nil _).mp hm
    subst t
    simp [descendLeft,splayLeft,popCascade,popCascadePairs,adjacentPairs,leftSpine,spliceMin]
  | some k =>
    let core := (descendLeft t []).1
    let path := (descendLeft t []).2
    have attach : attachLeft (.node k .nil core) path=t := by
      simpa [attachLeft,core,path] using descendLeft_attach t k [] hm
    have spine : leftSpine t=k::path.map Prod.fst := by
      rw [←attach,leftSpine_attachLeft]
      simp [leftSpine]
    have splice : spliceMin t=attachLeft core path := by
      rw [←attach,spliceMin_attachLeft (.node k .nil core) path (by simp)]
      rfl
    have bst : (attachLeft core path).IsBST := splice ▸ spliceMin_isBST valid
    change popCascade t=splayLeft core path
    rw [splayLeft_eq_foldl_cascade core path bst,popCascade,popCascadePairs,spine,splice]
    rfl

end DequeSplay.PinnedSpine
