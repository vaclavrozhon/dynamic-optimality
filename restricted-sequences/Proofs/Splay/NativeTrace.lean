import Splay.ClockedStep

/-! A completed word of literal Splay operations provides an actual clocked
forest trace. The native key denoting a surviving lifetime is mapped to
the date of its first remaining pop. No global name freshness is needed. -/
namespace DequeSplay
open Forest
namespace DeathClock

def state (s : Tree) : List Op → Nat → Tree
  | [],_ => s
  | _::_,0 => s
  | a::w,i+1 => state (s.applyOp a) w i

theorem state_succ (s : Tree) {w : List Op} (i : Nat) (valid : i<w.length) :
    (state s w i).applyOp w[i]=state s w (i+1) := by
  induction w generalizing s i with
  | nil => simp at valid
  | cons a w ih =>
    cases i with
    | zero => cases w <;> rfl
    | succ i => exact ih (s.applyOp a) i (by simpa using valid)

theorem state_nil (s : Tree) (w : List Op) : state s w 0=s := by cases w <;> rfl

end DeathClock
namespace NativeRun
open DeathClock

theorem tail_at {s t : Tree} {w : List Op} (run : NativeRun s w t) (i : Nat) :
    NativeRun (state s w i) (w.drop i) t := by
  induction run generalizing i with
  | nil => simp [state]; exact .nil _
  | cons step tail ih =>
    cases i with
    | zero => exact .cons step tail
    | succ i => simpa [state,step.eval] using ih i

theorem state_ordered {s t : Tree} {w : List Op} (run : NativeRun s w t) (o : s.Ordered) (i : Nat) :
    (state s w i).Ordered := by
  induction run generalizing i with
  | nil => exact o
  | cons step tail ih =>
    cases i with
    | zero => exact o
    | succ i => simpa [state,step.eval] using ih (step.ordered o) i

theorem finish_state {s t : Tree} {w : List Op} (run : NativeRun s w t) :
    state s w w.length=t := by
  have tail := run.tail_at w.length
  simp only [List.drop_length] at tail
  cases tail; rfl

theorem next_step {s t : Tree} {w : List Op} (run : NativeRun s w t) {i} (v : i<w.length) :
    NativeStep (state s w i) w[i] (state s w (i+1)) := by
  have h := run.tail_at i
  rw [List.drop_eq_getElem_cons v] at h
  have raw : NativeStep (state s w i) w[i] ((state s w i).applyOp w[i]) := by
    cases h with
    | cons step => rw [step.eval]; exact step
  simpa only [state_succ _ _ v] using raw

end NativeRun
namespace DeathClock

def nativeOp (w : List Op) (i : Nat) : Op := w[i]?.getD (.pop 0)

theorem nativeOp_get {w : List Op} {i : Nat} (v : i<w.length) : nativeOp w i=w[i] := by
  simp [nativeOp,List.getElem?_eq_getElem v]

/-- Native pairs and their dates can be recovered row by row under exactly
the same forest shape. This definition also assigns harmless terminal values
to the state and operation fields after the end of the word. -/
def lift {w : List Op} (run : NativeRun .nil w .nil) : Trace where
  n := w.length
  atTime i := (encode (state .nil w i)).rename (atDate i (w.drop i))
  op i := (nativeOp w i).rename (atDate i (w.drop i))
  start := by simp [state_nil,encode,rename]
  finish := by simp [run.finish_state,encode,rename]
  step i v := by
    rw [nativeOp_get v,List.drop_eq_getElem_cons v]
    exact native_step i (run.next_step v) (run.state_ordered (by simp [Tree.Ordered,Tree.inorder]) i)
      ((run.tail_at (i+1)).ready (run.state_ordered (by simp [Tree.Ordered,Tree.inorder]) _) rfl)

theorem lift_word {w : List Op} (run : NativeRun .nil w .nil) {i} (v : i<w.length) :
    (lift run).op i=w[i].rename (atDate i (w.drop i)) := by
  change (nativeOp w i).rename _=_
  rw [nativeOp_get v]

theorem lift_tree {w : List Op} (run : NativeRun .nil w .nil) (i : Nat) :
    (lift run).atTime i=(encode (state .nil w i)).rename (atDate i (w.drop i)) := rfl

theorem lift_length {w : List Op} (run : NativeRun .nil w .nil) : (lift run).n=w.length := rfl

end DeathClock
end DequeSplay

