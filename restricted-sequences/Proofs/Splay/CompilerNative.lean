import Splay.Trace

/-! Finite unclocked histories on the literal ordinary binary tree. A
minimum or maximum admission is checked against all currently live keys. -/
namespace DequeSplay

namespace Tree
def minKey : Tree → Option Nat
  | .nil => none
  | .node x .nil _ => some x
  | .node _ l@(.node ..) _ => l.minKey

def Above (lo : Nat) (t : Tree) := ∀x∈t.inorder,lo≤x

@[simp] theorem above_nil (lo : Nat) : Above lo .nil := by simp [Above,inorder]
@[simp] theorem above_node_iff {lo x : Nat} {a b : Tree} :
    Above lo (.node x a b) ↔ lo≤x ∧ Above lo a ∧ Above lo b := by
  simp only [Above,inorder,List.mem_append,List.mem_cons]
  constructor
  · intro f
    exact ⟨f x (Or.inr (Or.inl rfl)),fun v h=>f v (Or.inl h),fun v h=>f v (Or.inr (Or.inr h))⟩
  · rintro ⟨e,l,r⟩ v (h|h|h)
    · exact l v h
    · exact h ▸ e
    · exact r v h

theorem Above.lower {a b : Nat} {t : Tree} (h : Above b t) (lt : a≤b) : Above a t :=
  fun x m=>Nat.le_trans lt (h x m)
end Tree

inductive NativeStep : Tree → Op → Tree → Prop
  | push {x : Nat} {t : Tree} (small : ∀v∈t.inorder,x<v) :
      NativeStep t (.push x) (.node x .nil t)
  | pushMax {x : Nat} {t : Tree} (big : ∀v∈t.inorder,v<x) :
      NativeStep t (.pushMax x) (.node x t .nil)
  | shift (p y : Nat) (a b c : Tree) :
      NativeStep (.node p a (.node y b c)) (.shift y) (.node y (.node p a b) c)
  | pop {x : Nat} {t : Tree} (min : t.minKey=some x) :
      NativeStep t (.pop x) t.pop

inductive NativeRun : Tree → List Op → Tree → Prop
  | nil (t : Tree) : NativeRun t [] t
  | cons {s t u : Tree} {a : Op} {w : List Op} :
      NativeStep s a t → NativeRun t w u → NativeRun s (a::w) u

theorem NativeRun.append {s t u : Tree} {w q : List Op}
    (h : NativeRun s w t) (g : NativeRun t q u) : NativeRun s (w++q) u := by
  induction h with
  | nil => exact g
  | cons step _ ih => exact .cons step (ih g)

namespace NativeStep
theorem singleton {a b : Tree} {op : Op} (h : NativeStep a op b) :
    NativeRun a [op] b := .cons h (.nil _)
end NativeStep

end DequeSplay
