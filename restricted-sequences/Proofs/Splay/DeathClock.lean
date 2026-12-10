import Splay.NativeInventory

/-! Every live native key has a well-defined next pop. Its next-pop date
is strictly order-preserving on the present inventory; raw names can be
reused by later, disjoint lifetimes. -/
namespace DequeSplay
open Forest
namespace DeathClock

def next : List Op → Nat → Nat
  | [],_ => 0
  | a::w,x => if a=.pop x then 0 else next w x+1

def atDate (i : Nat) (w : List Op) (x : Nat) : Nat := i+next w x

structure Ready (xs : List Nat) (w : List Op) : Prop where
  occurs : ∀x∈xs, next w x<w.length
  ordered : xs.Pairwise (fun x y=>next w x<next w y)

theorem Ready.sublist {as bs : List Nat} {w : List Op}
    (whole : Ready bs w) (sub : as.Sublist bs) : Ready as w :=
  ⟨fun _ hx=>whole.occurs _ (sub.subset hx),whole.ordered.sublist sub⟩

theorem Ready.skip {xs : List Nat} {w : List Op} {a : Op} (whole : Ready xs w)
    (skip : ∀x∈xs,a≠.pop x) : Ready xs (a::w) := by
  refine ⟨?_,?_⟩
  · intro x m; simpa [next,skip x m] using whole.occurs x m
  · exact whole.ordered.imp_of_mem (fun {x y} mx my lt=>by
      simpa [next,skip x mx,skip y my] using lt)

theorem Ready.clock_order {xs w} (h : Ready xs w) (i : Nat) :
    (xs.map (atDate i w)).Pairwise (·<·) := by
  apply List.pairwise_map.mpr
  exact h.ordered.imp (fun lt=>Nat.add_lt_add_left lt i)

theorem backward {s t : Tree} {op : Op} {w : List Op} (step : NativeStep s op t)
    (o : s.Ordered) (after : Ready t.inorder w) : Ready s.inorder (op::w) := by
  cases step with
  | push small =>
    exact (after.sublist (List.Sublist.cons _ (List.Sublist.refl _))).skip (by simp)
  | pushMax big =>
    exact (after.sublist (List.sublist_append_left _ _)).skip (by simp)
  | shift p y a b c =>
    have same := after.skip (a:=.shift y) (by simp)
    simpa only [Tree.inorder,List.append_assoc,List.cons_append] using same
  | @pop x s min =>
    have eq := Tree.min_pop_inorder min
    unfold Tree.Ordered at o
    rw [eq] at o ⊢
    have low := (List.pairwise_cons.mp o).1
    have skip := after.skip (a:=.pop x) (by
      intro y m; have := low y m
      simp; omega)
    constructor
    · intro z mx
      rcases List.mem_cons.mp mx with rfl|m
      · simp [next]
      · exact skip.occurs _ m
    · exact List.pairwise_cons.mpr ⟨fun y m=>by
          have ne : _≠y := Nat.ne_of_lt (low y m)
          simp [next,ne],skip.ordered⟩

end DeathClock
namespace NativeRun
open DeathClock

theorem ready {s t : Tree} {w : List Op} (run : NativeRun s w t)
    (o : s.Ordered) (empty : t=.nil) : Ready s.inorder w := by
  induction run with
  | nil u => subst u; exact ⟨by simp [Tree.inorder],by simp [Tree.inorder]⟩
  | cons step tail ih => exact backward step o (ih (step.ordered o) empty)

end NativeRun
end DequeSplay

