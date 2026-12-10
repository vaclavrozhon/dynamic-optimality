import Splay.NativeInventory

/-! A true row with explicit singleton and paired positions on the minimum
spine. The deleted source is separate. A singleton's child list is untouched.
Every actual pair makes the larger vertex a new child of the smaller one. -/
namespace DequeSplay.Relaxed
open Forest

inductive SpineMatch where
  | done
  | single (x : Nat) (kids : Forest) (rest : SpineMatch)
  | pair (x : Nat) (kids : Forest) (y : Nat) (more : Forest) (rest : SpineMatch)
  deriving Repr, Inhabited
namespace SpineMatch
def before : SpineMatch→Forest
  | .done=>.nil
  | .single x X m=>.cons x X m.before
  | .pair x X y Y m=>.cons x X (.cons y Y m.before)
def after : SpineMatch→Forest
  | .done=>.nil
  | .single x X m=>.cons x X m.after
  | .pair x X y Y m=>.cons x (X++one y Y) m.after
def links : SpineMatch→List (Nat×Nat)
  | .done=>[]
  | .single _ _ m=>m.links
  | .pair x _ y _ m=>(x,y)::m.links
def singles : SpineMatch→Nat
  | .done=>0
  | .single _ _ m=>m.singles+1
  | .pair _ _ _ _ m=>m.singles
def standard : Forest→SpineMatch
  | .nil=>.done
  | .cons x X .nil=>.single x X .done
  | .cons x X (.cons y Y rest)=>.pair x X y Y (standard rest)
@[simp] theorem standard_before (s : Forest) : (standard s).before=s := by
  induction s using Forest.pairOff.induct <;> simp_all [standard,before]
@[simp] theorem standard_after (s : Forest) : (standard s).after=s.pairOff := by
  induction s using Forest.pairOff.induct <;> simp_all [standard,after,Forest.pairOff,one]
@[simp] theorem standard_links (s : Forest) : (standard s).links=s.links := by
  induction s using Forest.pairOff.induct <;> simp_all [standard,links,Forest.links]
theorem standard_singles (s : Forest) : (standard s).singles≤1 := by
  induction s using Forest.pairOff.induct <;> simp_all [standard,singles]
@[simp] theorem labels_after (m : SpineMatch) : m.after.labels=m.before.labels := by
  induction m <;> simp_all [before,after,labels,one,List.append_assoc]
end SpineMatch

inductive Step (q t : Nat) : Forest→Op→List (Nat×Nat)→Forest→Prop
  | push (x : Nat) (s : Forest) (future : t<x) (small : ∀ y∈s.labels,x<y) :
      Step q t s (.push x) [] (one x s)
  | pushMax (x : Nat) (s : Forest) (future : t<x) (big : ∀ y∈s.labels,y<x) :
      Step q t s (.pushMax x) [] (s++one x .nil)
  | shift (pre kids Y : Forest) (p y : Nat) :
      Step q t (pre++one p (kids++one y Y)) (.shift y) [] ((pre++one p kids)++one y Y)
  | pop (kids : Forest) (m : SpineMatch) (bound : m.singles≤q) :
      Step q t (.cons t kids m.before) (.pop t) m.links (kids++m.after)

structure Trace (q : Nat) where
  n : Nat
  atTime : Nat→Forest
  op : Nat→Op
  pairs : Nat→List (Nat×Nat)
  start : atTime 0=.nil
  finish : atTime n=.nil
  step : ∀t,t<n→Step q t (atTime t) (op t) (pairs t) (atTime (t+1))
  outside : ∀t,n≤t→pairs t=[]

def Trace.cost {q} (H : Trace q) := ((List.range H.n).map fun t=>(H.pairs t).length).sum

theorem Step.ordered {q t s op es b} (step : Step q t s op es b) (o : s.Ordered) : b.Ordered := by
  cases step with
  | push x s f h => exact (DequeSplay.Step.push x s f h).ordered o
  | pushMax x s f h => exact (DequeSplay.Step.pushMax x s f h).ordered o
  | shift p K Y x y => exact (DequeSplay.Step.shift (t:=t) p K Y x y).ordered o
  | pop K m bound =>
    simpa [Forest.Ordered,Forest.labels] using (List.pairwise_cons.mp o).2

theorem Trace.ordered {q} (H : Trace q) (t : Nat) (v : t≤H.n) : (H.atTime t).Ordered := by
  induction t with
  | zero => simp [H.start,Forest.Ordered,Forest.labels]
  | succ t ih => exact (H.step t (by omega)).ordered (ih (by omega))

theorem Step.next_pop {q t s x es b} (h : Step q t s (.pop x) es b) :
    x=t ∧ ∃(K : Forest) (m : SpineMatch), s=.cons x K m.before ∧ b=K++m.after ∧ es=m.links ∧ m.singles≤q := by
  cases h
  exact ⟨rfl,_,_,rfl,rfl,rfl,by assumption⟩

end DequeSplay.Relaxed
