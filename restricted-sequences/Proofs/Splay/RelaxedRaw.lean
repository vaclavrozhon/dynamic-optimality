import Splay.RelaxedNear
import Splay.NativeCosts

/-! Unclocked finite words contain the actual chosen matching, so two
rows with the same deleted name can have different legitimate outcomes. -/
namespace DequeSplay.Relaxed
open Forest Tree

inductive Event where
  | native (state : Tree) (action : Op)
  | near (row : NearMatch)
  deriving Repr
namespace Event
def op : Event→Op
  | .native _ a=>a
  | .near m=>.pop m.sourceName
def before : Event→Tree
  | .native s _=>s
  | .near m=>m.before
def after : Event→Tree
  | .native s a=>s.applyOp a
  | .near m=>m.after
def links : Event→List (Nat×Nat)
  | .native s (.pop _)=>match encode s with | .nil=>[] | .cons _ _ rest=>rest.links
  | .native _ _=>[]
  | .near m=>m.spine.links
def Legal (q : Nat) : Event→Prop
  | .native s a=>1≤q ∧ NativeStep s a (s.applyOp a)
  | .near m=>m.singles≤q
theorem ordered {q} {e : Event} (h : e.Legal q) (o : e.before.Ordered) : e.after.Ordered := by
  cases e with
  | native s a=>exact h.2.ordered o
  | near m=>
    change m.before.inorder.Pairwise (·<·) at o
    rw [m.inorder] at o
    exact (List.pairwise_cons.mp o).2
theorem native_price (s : Tree) (a : Op) : (Event.native s a).links.length=a.nativePairs s := by
  cases a <;> cases h : encode s <;> simp [links,Op.nativePairs,h]
end Event

inductive Run (q : Nat) : Tree → List Event → Tree → Prop
  | nil (t : Tree) : Run q t [] t
  | cons {e : Event} {w : List Event} {u : Tree} :
      e.Legal q → Run q e.after w u → Run q e.before (e::w) u

theorem Run.append {q s t u w v} (h : Run q s w t) (g : Run q t v u) :
    Run q s (w++v) u := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

def fees (w : List Event) := (w.map (fun e=>e.links.length)).sum
@[simp] theorem fees_append (w v : List Event) : fees (w++v)=fees w+fees v := by simp [fees]

theorem of_native {q s t w} (bound : 1≤q) (h : NativeRun s w t) :
    ∃v,Run q s v t ∧ v.map Event.op=w ∧ fees v=nativeCost s w := by
  induction h with
  | nil t => exact ⟨[],.nil _,rfl,rfl⟩
  | @cons a b c op w step _ ih =>
    obtain ⟨v,run,ops,fee⟩:=ih
    have legal : (Event.native a op).Legal q := by
      refine ⟨bound,?_⟩; rw [step.eval]; exact step
    have rest : Run q (Event.native a op).after v c := by simpa [Event.after,step.eval] using run
    refine ⟨.native a op::v,.cons legal rest,by simp [Event.op,ops],?_⟩
    simp only [fees,List.map_cons,List.sum_cons,Event.native_price,nativeCost,step.eval]
    change _ + fees v = _
    rw [fee]

end DequeSplay.Relaxed
