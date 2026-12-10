import Splay.RelaxedCompiler
import Splay.RelaxedClock

/-! A concrete reduced arm with arbitrary prescribed initial BST gives a
literal death-labelled, minimum-admission-only trace. No bound on such
traces is assumed in this transfer. -/
namespace DequeSplay.Relaxed
open Forest Tree

private theorem rename_min {a : Op} (f : Nat→Nat) (h : ∀x,a≠.pushMax x) (x : Nat) :
    a.rename f≠.pushMax x := by
  cases a <;> simp_all [Op.rename]

private theorem dated_pure {w : List Event} (pure : OnlyMin w) (i : Nat)
    (e : DatedEvent) (mem : e∈dateEvents i w) (x : Nat) : e.op≠.pushMax x := by
  induction w generalizing i e with
  | nil=>simp [dateEvents] at mem
  | cons a w ih=>
    have clean (y : Nat) : a.op≠.pushMax y := fun bad=>pure y
      (List.mem_cons.mpr (Or.inl bad.symm))
    have tail : OnlyMin w := fun y h=>pure y (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp mem with rfl|m
    · exact rename_min _ clean x
    · exact ih tail (i+1) e m

theorem Run.dated_min {q w} (r : Run q .nil w .nil) (pure : OnlyMin w) :
    ∃H : Trace q,H.n=w.length ∧ H.cost=fees w ∧ ∀t<H.n,∀x,H.op t≠.pushMax x := by
  have run:=clock_run r (by simp [Tree.Ordered,Tree.inorder]) rfl 0
  let H:=run.trace
  refine ⟨H,dateEvents_len _ _,run.trace_cost.trans (dateEvents_fees _ _),?_⟩
  intro t v x
  change t<(dateEvents 0 w).length at v
  change (((dateEvents 0 w)[t]?).map DatedEvent.op).getD (.pop 0)≠.pushMax x
  simp only [List.getElem?_eq_getElem v,Option.map_some,Option.getD_some]
  exact dated_pure pure 0 _ (List.getElem_mem v) x

theorem History.to_trace {q s n fee} (h : History q s .nil n fee) (ord : s.Ordered) (pos : 1≤q) :
    ∃H : Trace q,H.n≤10*s.inorder.length+(4*q+10)*n ∧ fee≤H.cost ∧
      ∀t<H.n,∀x,H.op t≠.pushMax x := by
  obtain ⟨w,run,pure,paid,short⟩:=h.emptying ord pos
  obtain ⟨H,len,cost,noMax⟩:=run.dated_min pure
  exact ⟨H,len ▸ short,cost ▸ paid,noMax⟩

end DequeSplay.Relaxed
