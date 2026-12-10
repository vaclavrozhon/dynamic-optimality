import Splay.RelaxedRaw

/-! The future minimum-removal dates label unclocked key lifetimes. Only
the inorder inventory is used to compute the clock. The chosen links are
transported individually, including every relaxed row. -/
namespace DequeSplay.Relaxed
open Forest Tree DeathClock

private theorem sameDate {i : Nat} {op : Op} {w : List Op} {x : Nat}
    (e : op≠.pop x) : atDate i (op::w) x=atDate (i+1) w x := by
  simp [atDate,next,e]; omega

theorem Event.backward {q : Nat} {e : Event} {w : List Op} (h : e.Legal q) (ord : e.before.Ordered)
    (ready : Ready e.after.inorder w) : Ready e.before.inorder (e.op::w) := by
  cases e with
  | native s op=> exact DeathClock.backward h.2 ord ready
  | near m =>
    change Ready m.after.inorder w at ready
    change Ready m.before.inorder (.pop m.sourceName::w)
    change m.before.inorder.Pairwise (·<·) at ord
    rw [m.inorder] at ord ⊢
    have low := (List.pairwise_cons.mp ord).1
    have skip := ready.skip (a:=.pop m.sourceName) (by
      intro y mem; have := low y mem; simp; omega)
    constructor
    · intro z mz
      rcases List.mem_cons.mp mz with rfl|mem
      · simp [next]
      · exact skip.occurs _ mem
    · exact List.pairwise_cons.mpr ⟨fun y mem=>by
          have ne := Nat.ne_of_lt (low y mem)
          simp [next,ne],skip.ordered⟩

theorem Run.ready {q s t w} (h : Run q s w t) (ord : s.Ordered) (finish : t=.nil) :
    Ready s.inorder (w.map Event.op) := by
  induction h with
  | nil t => subst t; exact ⟨by simp [Tree.inorder],by simp [Tree.inorder]⟩
  | cons h _ ih => exact Event.backward h ord (ih (Event.ordered h ord) finish)

def ordinaryLinks (s : Forest) : Op→List (Nat×Nat)
  | .pop _=>match s with | .nil=>[] | .cons _ _ r=>r.links
  | _=>[]

theorem embed_step {q t s a u} (bound : 1≤q) (step : DequeSplay.Step t s a u) :
    Step q t s a (ordinaryLinks s a) u := by
  cases step with
  | push x s f small=>exact .push x s f small
  | pushMax x s f big=>exact .pushMax x s f big
  | shift pre k Y p y=>exact .shift pre k Y p y
  | pop kids rest=>
    simpa [ordinaryLinks] using (Step.pop (t:=t) (q:=q) kids (SpineMatch.standard rest)
       (Nat.le_trans (SpineMatch.standard_singles _) bound))

theorem Event.clock_step {q} (e : Event) (i : Nat) (w : List Op) (h : e.Legal q)
    (ord : e.before.Ordered) (after : Ready e.after.inorder w) :
    let f := atDate i (e.op::w)
    Step q i ((encode e.before).rename f) (e.op.rename f)
      (e.links.map (fun (x,y)=>(f x,f y))) ((encode e.after).rename (atDate (i+1) w)) := by
  cases e with
  | native s op =>
    have st := DeathClock.native_step i h.2 ord after
    have taken := embed_step h.1 st
    let f := atDate i (op::w)
    have eq : ordinaryLinks ((encode s).rename f) (op.rename f)=
        (Event.native s op).links.map (fun (x,y)=>(f x,f y)) := by
      cases op <;> cases u : encode s <;> simp [ordinaryLinks,Event.links,Op.rename,u,Forest.rename]
    change Step q i ((encode s).rename f) (op.rename f)
      ((Event.native s op).links.map (fun (x,y)=>(f x,f y))) _
    rw [←eq]
    exact taken
  | near m =>
    let f := atDate i (.pop m.sourceName::w)
    have fx : f m.sourceName=i := by simp [f,atDate,next]
    have o : m.before.inorder.Pairwise (·<·) := ord
    rw [m.inorder] at o
    have low := (List.pairwise_cons.mp o).1
    have keep : (encode m.after).rename (atDate (i+1) w)=(encode m.after).rename f := by
      apply rename_congr
      intro y mem
      rw [encode_labels] at mem
      exact (sameDate (by simp [Nat.ne_of_lt (low y mem)] : Op.pop m.sourceName≠.pop y)).symm
    change Step q i ((encode m.before).rename f) (.pop (f m.sourceName))
      (m.spine.links.map (fun (x,y)=>(f x,f y))) ((encode m.after).rename (atDate (i+1) w))
    rw [keep,m.result_shape,m.source_shape,fx]
    simpa [Forest.rename,fx] using (Step.pop (q:=q) (t:=i) (m.children.rename f) (m.spine.rename f)
      (by simpa using (show m.singles≤q from h)))

structure DatedEvent where
  before : Forest
  op : Op
  links : List (Nat×Nat)
  after : Forest


inductive DatedRun (q : Nat) : Nat→Forest→List DatedEvent→Forest→Prop
  | nil (i : Nat) (s : Forest) : DatedRun q i s [] s
  | cons {i : Nat} {e : DatedEvent} {w : List DatedEvent} {u : Forest} :
      Step q i e.before e.op e.links e.after → DatedRun q (i+1) e.after w u →
      DatedRun q i e.before (e::w) u

def dateEvents (i : Nat) : List Event→List DatedEvent
  | []=>[]
  | e::w=>
    let ops := w.map Event.op
    let f := atDate i (e.op::ops)
    ⟨(encode e.before).rename f,e.op.rename f,e.links.map (fun (x,y)=>(f x,f y)),
      (encode e.after).rename (atDate (i+1) ops)⟩::dateEvents (i+1) w

theorem clock_run {q s t w} (h : Run q s w t) (ord : s.Ordered) (finish : t=.nil) (i : Nat) :
    DatedRun q i ((encode s).rename (atDate i (w.map Event.op))) (dateEvents i w) .nil := by
  induction h generalizing i with
  | nil s =>
    subst s; exact .nil i _
  | @cons e w u h tail ih =>
    let f := atDate i (e.op::w.map Event.op)
    let d : DatedEvent := ⟨(encode e.before).rename f,e.op.rename f,
      e.links.map (fun (x,y)=>(f x,f y)),(encode e.after).rename (atDate (i+1) (w.map Event.op))⟩
    exact DatedRun.cons (e:=d)
      (e.clock_step i (w.map Event.op) h ord (tail.ready (Event.ordered h ord) finish))
      (ih (Event.ordered h ord) finish (i+1))

def datedState (s : Forest) : List DatedEvent→Nat→Forest
  | [],_=>s
  | _::_,0=>s
  | e::w,t+1=>datedState e.after w t

@[simp] theorem datedState_zero (s : Forest) (w : List DatedEvent) : datedState s w 0=s := by cases w <;> rfl

theorem DatedRun.end_state {q i s w u} (h : DatedRun q i s w u) : datedState s w w.length=u := by
  induction h with
  | nil=>rfl
  | cons _ _ ih=>exact ih

theorem DatedRun.get_step {q i s w u} (run : DatedRun q i s w u) (t : Nat) (v : t<w.length) :
    Step q (i+t) (datedState s w t) w[t].op w[t].links (datedState s w (t+1)) := by
  induction run generalizing t with
  | nil=>simp at v
  | cons h _ ih=>
    cases t with
    | zero=>simpa [datedState] using h
    | succ t=>simpa [datedState,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih t (by simpa using v)

def DatedRun.trace {q w} (h : DatedRun q 0 .nil w .nil) : Trace q where
  n:=w.length
  atTime:=datedState .nil w
  op:=fun t=>(w[t]?).map DatedEvent.op |>.getD (.pop 0)
  pairs:=fun t=>(w[t]?).map DatedEvent.links |>.getD []
  start:=by cases w <;> rfl
  finish:=h.end_state
  step t v:=by simpa only [List.getElem?_eq_getElem v,Option.map_some,Option.getD_some,Nat.zero_add] using h.get_step t v
  outside t v:=by simp [List.getElem?_eq_none_iff.mpr v]

@[simp] theorem dateEvents_len (i : Nat) (w : List Event) : (dateEvents i w).length=w.length := by
  induction w generalizing i <;> simp_all [dateEvents]

theorem dateEvents_fees (i : Nat) (w : List Event) :
    ((dateEvents i w).map (fun e=>e.links.length)).sum=fees w := by
  induction w generalizing i with
  | nil=>rfl
  | cons e w ih=>simp only [dateEvents,List.map_cons,List.sum_cons,List.length_map,ih];rfl

theorem DatedRun.trace_cost {q w} (h : DatedRun q 0 .nil w .nil) :
    h.trace.cost=(w.map (fun e=>e.links.length)).sum := by
  change ((List.range w.length).map (fun i=>((w[i]?.map DatedEvent.links).getD []).length)).sum=_
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have v : i<w.length := by simpa using hj
    simp [v]

theorem Run.dated {q w} (r : Run q .nil w .nil) :
    ∃H : Trace q,H.n=w.length ∧ H.cost=fees w := by
  have run := clock_run r (by simp [Tree.Ordered,Tree.inorder]) rfl 0
  let H:=run.trace
  exact ⟨H,dateEvents_len _ _,run.trace_cost.trans (dateEvents_fees _ _)⟩

end DequeSplay.Relaxed
