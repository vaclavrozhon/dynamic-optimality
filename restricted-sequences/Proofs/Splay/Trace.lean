import Splay.RootForest

/-! A clocked, fully physical history. On a removal the label is its
chronological date. A shift names its actual promoted child. -/
namespace DequeSplay

inductive Op where
  | push (x : Nat)
  | pushMax (x : Nat)
  | shift (x : Nat)
  | pop (x : Nat)
  deriving DecidableEq, Repr

namespace Forest

def edges : Forest → List (Nat × Nat)
  | .nil => []
  | .cons x X rest => X.roots.map (fun y=>(x,y)) ++ X.edges ++ rest.edges

@[simp] theorem edges_append (a b : Forest) : (a++b).edges=a.edges++b.edges := by
  induction a <;> simp_all [edges,List.append_assoc]

theorem links_inputs (as : Forest) (x y : Nat) (h : (x,y)∈as.links) :
    x∈as.roots ∧ y∈as.roots := by
  induction as using pairOff.induct with
  | case1 => simp [links] at h
  | case2 a A => simp [links] at h
  | case3 a A b B rest ih =>
    simp only [links,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|h
    · simp [roots]
    · have ⟨xv,yv⟩ := ih h; simp [roots,xv,yv]

theorem pairOff_roots (as : Forest) (x : Nat) (m : x∈as.pairOff.roots) : x∈as.roots := by
  induction as using pairOff.induct with
  | case1 => simp [pairOff,roots] at m
  | case2 a A => simpa [pairOff,one] using m
  | case3 a A b B rest ih =>
    simp only [pairOff,roots,List.mem_cons] at m ⊢
    exact m.elim Or.inl (fun h=>Or.inr (.inr (ih h)))

theorem pairOff_edges (as : Forest) (x y : Nat) :
    (x,y)∈as.pairOff.edges ↔ (x,y)∈as.edges ∨ (x,y)∈as.links := by
  induction as using pairOff.induct with
  | case1 => simp [pairOff,edges,links]
  | case2 a A => simp [pairOff,edges,links,one]
  | case3 a A b B rest ih =>
    simp only [pairOff,links,edges,edges_append,roots_append,one,roots,edges,
      List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_cons,
      ih,Prod.mk.injEq]
    grind

def Ordered (s : Forest) := s.labels.Pairwise (· < ·)

end Forest

open Forest

inductive Step (t : Nat) : Forest → Op → Forest → Prop
  | push (x : Nat) (s : Forest) (future : t<x) (small : ∀ y∈s.labels,x<y) :
      Step t s (.push x) (one x s)
  | pushMax (x : Nat) (s : Forest) (future : t<x) (big : ∀ y∈s.labels,y<x) :
      Step t s (.pushMax x) (s++one x .nil)
  | shift (pre kids Y : Forest) (p y : Nat) :
      Step t (pre++one p (kids++one y Y)) (.shift y) ((pre++one p kids)++one y Y)
  | pop (kids rest : Forest) :
      Step t (.cons t kids rest) (.pop t) (kids++rest.pairOff)

namespace Step

theorem ordered {t a op b} (step : Step t a op b) (o : a.Ordered) : b.Ordered := by
  cases step with
  | push x s future small =>
    simpa [Forest.Ordered,Forest.one,Forest.labels] using List.pairwise_cons.mpr ⟨small,o⟩
  | pushMax x s future big =>
    simp only [Forest.Ordered,Forest.labels_append,Forest.one,Forest.labels,List.append_nil] at *
    apply List.pairwise_append.mpr; refine ⟨o,by simp,?_⟩
    intro y m z h; simp at h; subst z; exact big y m
  | shift pre kids Y p y =>
    simpa [Forest.Ordered,Forest.one,Forest.labels,List.append_assoc] using o
  | pop kids rest =>
    simpa [Forest.Ordered] using (List.pairwise_cons.mp o).2

theorem next_pop {t a x b} (step : Step t a (.pop x) b) :
    x=t ∧ ∃kids rest, a=.cons x kids rest ∧ b=kids++rest.pairOff := by
  cases step; exact ⟨rfl,_,_,rfl,rfl⟩

end Step

structure Trace where
  n : Nat
  atTime : Nat → Forest
  op : Nat → Op
  start : atTime 0=.nil
  finish : atTime n=.nil
  step : ∀t,t<n → Step t (atTime t) (op t) (atTime (t+1))

namespace Trace

theorem ordered (H : Trace) (t : Nat) (valid : t≤H.n) : (H.atTime t).Ordered := by
  induction t with
  | zero => simp [H.start,Forest.Ordered,Forest.labels]
  | succ t ih => exact (H.step t (by omega)).ordered (ih (by omega))

def pairs (H : Trace) (t : Nat) : List (Nat × Nat) :=
  match H.op t, H.atTime t with
  | .pop _, .cons _ _ rest => rest.links
  | _,_ => []

def cost (H : Trace) : Nat := ((List.range H.n).map fun t=>(H.pairs t).length).sum

def population (H : Trace) : Nat :=
  ((List.range H.n).filter (fun t=>match H.op t with | .pop _ => true | _=>false)).length

end Trace
end DequeSplay
