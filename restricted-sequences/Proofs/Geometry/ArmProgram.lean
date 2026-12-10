import Geometry.NormalizedArm

/-! Construct the normalized height/lifetime model from a finite stack execution.
Precise heights, event labels, and contacts are output data, not certificates
the caller must supply. The physical stack starts and finishes empty. -/
namespace DequeArm
attribute [local instance] Classical.propDecidable

/-- A literal edit of one stack. The labels name the unique future pop dates. -/
def Edit (op : Op) (t : Nat) (old next : List Nat) : Prop :=
  match op with
  | .push x => next=x::old
  | .near => old=t::next
  | .far _ | .idle => next=old

structure FiniteRun where
  length : Nat
  op : Nat → Op
  keys : Nat → List Nat
  start : keys 0=[]
  edit : ∀ t, Edit (op t) t (keys t) (keys (t+1))
  finish : ∀t, length≤t → op t=.idle ∧ keys t=[]

namespace FiniteRun
variable (E : FiniteRun)

theorem sorted_future (E : FiniteRun) (t : Nat) : (E.keys t).Pairwise (· < ·) ∧ ∀x∈E.keys t, t≤x := by
  by_cases ended : E.length≤t
  · simp [(E.finish t ended).2]
  · have next := E.sorted_future (t+1)
    have ed := E.edit t
    cases op : E.op t with
    | near =>
      rw [op] at ed
      change E.keys t=t::E.keys (t+1) at ed
      rw [ed]
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx=>next.2 x hx,next.1⟩,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with eq | mem
      · omega
      · have := next.2 x mem; omega
    | push x =>
      rw [op] at ed
      change E.keys (t+1)=x::E.keys t at ed
      rw [ed] at next
      exact ⟨(List.pairwise_cons.mp next.1).2,fun y hy=>Nat.le_trans (Nat.le_succ _) (next.2 y (List.mem_cons_of_mem _ hy))⟩
    | far _ | idle =>
      rw [op] at ed
      change E.keys (t+1)=E.keys t at ed
      rw [ed] at next
      exact ⟨next.1,fun x hx=>Nat.le_trans (Nat.le_succ _) (next.2 x hx)⟩
termination_by E.length-t

theorem push_dates {x b : Nat} (push : E.op b=.push x) :
    b<x ∧ x∈E.keys (b+1) ∧ x∉E.keys b := by
  have ed := E.edit b
  rw [push] at ed
  change E.keys (b+1)=x::E.keys b at ed
  have hn := E.sorted_future (b+1)
  rw [ed] at hn
  have lt := hn.2 _ List.mem_cons_self
  exact ⟨lt,ed ▸ List.mem_cons_self,fun old=>Nat.lt_irrefl _ ((List.pairwise_cons.mp hn.1).1 _ old)⟩

theorem retained {x a b : Nat} (alive : x∈E.keys a) (lo : a≤b) (hi : b≤x) :
    x∈E.keys b := by
  induction lo with
  | refl => exact alive
  | @step t le ih =>
    have prev := ih (by omega)
    have ed := E.edit t
    cases h : E.op t with
    | push z =>
      simp only [h,Edit] at ed
      exact ed ▸ List.mem_cons_of_mem _ prev
    | idle | far _ =>
      simp only [h,Edit] at ed
      exact ed ▸ prev
    | near =>
      simp only [h,Edit] at ed
      rw [ed] at prev
      exact (List.mem_cons.mp prev).resolve_left (by omega)

theorem earlier_push {x t : Nat} (live : x∈E.keys t) : ∃ b, b<t ∧ E.op b=.push x := by
  induction t with
  | zero => simp [E.start] at live
  | succ t ih =>
    have ed := E.edit t
    by_cases prev : x∈E.keys t
    · obtain ⟨b,lt,h⟩ := ih prev; exact ⟨b,by omega,h⟩
    · cases op : E.op t with
      | push y =>
        simp only [op,Edit] at ed; rw [ed] at live
        have eq := (List.mem_cons.mp live).resolve_right prev
        exact ⟨t,by omega,eq ▸ op⟩
      | near =>
        simp only [op,Edit] at ed
        exact False.elim (prev (ed ▸ List.mem_cons_of_mem _ live))
      | idle | far _ =>
        simp only [op,Edit] at ed; exact False.elim (prev (ed ▸ live))

theorem push_unique {x a b : Nat} (p : E.op a=.push x) (q : E.op b=.push x) : a=b := by
  have ha := E.push_dates p; have hb := E.push_dates q
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact False.elim (hb.2.2 (E.retained ha.2.1 lt (by omega)))
  · exact eq
  · exact False.elim (ha.2.2 (E.retained hb.2.1 gt (by omega)))

noncomputable def birth (x : Nat) :=
  if h : ∃ b, E.op b=.push x then h.choose else x

theorem birth_of_push {x b : Nat} (p : E.op b=.push x) : E.birth x=b := by
  have yes : ∃ b, E.op b=.push x := ⟨b,p⟩
  rw [birth,dite_eq_left yes]
  exact E.push_unique yes.choose_spec p

theorem active {x t : Nat} : x∈E.keys t ↔ LiveAt E.birth x t := by
  constructor
  · intro h
    obtain ⟨b,lt,push⟩ := E.earlier_push h
    exact ⟨E.birth_of_push push ▸ lt,(E.sorted_future t).2 x h⟩
  · rintro ⟨born,alive⟩
    by_cases yes : ∃ b, E.op b=.push x
    · obtain ⟨b,push⟩ := yes
      rw [E.birth_of_push push] at born
      exact E.retained (E.push_dates push).2.1 born alive
    · simp [birth,yes] at born; omega

/-- The numerical state is constructed by chronological recursion. The value
of an unborn key is a stored birth alias, ignored by both scan directions. -/
noncomputable def heights : Nat → Nat → Nat
  | 0 => E.birth
  | t+1 =>
    let h := heights t
    fun x => if TouchAt E.op E.birth (fun y _=>h y) x t then t else h x

noncomputable def arm : Arm where
  op := E.op
  birth := E.birth
  keys := E.keys
  before x t := E.heights t x
  inventory := E.active
  sorted t := (E.sorted_future t).1
  edit t := by
    have h := E.edit t
    cases op : E.op t with
    | push x => exact ⟨E.birth_of_push op,(E.push_dates op).1,by simpa [Edit,op] using h⟩
    | idle | near | far _ => simpa [Edit,op] using h
  initial _ := rfl
  update x t := by
    change (if TouchAt _ _ _ x t then _ else _) = _
    rfl

end FiniteRun
end DequeArm

namespace DequeArm

inductive Command where
  | idle | push | near | far (cut : Int)
  deriving DecidableEq, Repr

def Op.command : Op → Command
  | .idle => .idle
  | .push _ => .push
  | .near => .near
  | .far k => .far k

/-- Ordinary stack discipline, specified only by its live count. The end is
empty; a pop at zero is impossible. No identifiers or contact dates occur. -/
inductive Balanced : Nat → List Command → Prop where
  | done : Balanced 0 []
  | push {d w} : Balanced (d+1) w → Balanced d (.push::w)
  | near {d w} : Balanced d w → Balanced (d+1) (.near::w)
  | far {d w} (cut : Int) : Balanced d w → Balanced d (.far cut::w)
  | idle {d w} : Balanced d w → Balanced d (.idle::w)

private structure Tail (s : Nat) (w : List Command) where
  op : Nat → Op
  keys : Nat → List Nat
  edit : ∀ t, s≤t → Edit (op t) t (keys t) (keys (t+1))
  finish : ∀ t, s+w.length≤t → op t=.idle ∧ keys t=[]
  code : ∀i (hi : i<w.length), (op (s+i)).command=w[i]

private def prepend {s w} (tail : Tail (s+1) w) (h : Op) (old : List Nat)
    (ok : Edit h s old (tail.keys (s+1))) : Tail s (h.command::w) where
  op t := if t=s then h else tail.op t
  keys t := if t=s then old else tail.keys t
  edit t lo := by
    have ne : t+1≠s := by omega
    by_cases eq : t=s
    · subst t; simpa [ne] using ok
    · simpa [eq,ne] using tail.edit t (by omega)
  finish t hi := by
    have next : s+1+w.length≤t := by simp at hi; omega
    have ne : t≠s := by omega
    simpa [ne] using tail.finish t next
  code i hi := by
    cases i with
    | zero => simp
    | succ i =>
      have lt : i<w.length := by simp at hi; omega
      have ne : s+(i+1)≠s := by omega
      simpa [ne,Nat.add_assoc,Nat.add_comm 1 i] using tail.code i lt

/-- Scanning a word backwards labels each pushed key by the next unmatched pop
on its own arm; the forward actions still have their original thresholds. -/
private theorem label_tail {d w} (valid : Balanced d w) (s : Nat) :
    ∃ e : Tail s w, (e.keys s).length=d := by
  induction valid generalizing s with
  | done =>
    exact ⟨⟨fun _=>.idle,fun _=>[],fun _ _=>rfl,fun _ _=>⟨rfl,rfl⟩,
      fun _ bad=>False.elim (Nat.not_lt_zero _ bad)⟩,rfl⟩
  | @push d w rest ih =>
    obtain ⟨e,cnt⟩ := ih (s+1)
    cases eq : e.keys (s+1) with
    | nil => simp [eq] at cnt
    | cons x xs =>
      exact ⟨prepend e (.push x) xs eq,by simpa [prepend,eq] using cnt⟩
  | @near d w rest ih =>
    obtain ⟨e,cnt⟩ := ih (s+1)
    exact ⟨prepend e .near (s::e.keys (s+1)) rfl,by simp [prepend,cnt]⟩
  | @far d w k rest ih =>
    obtain ⟨e,cnt⟩ := ih (s+1)
    exact ⟨prepend e (.far k) (e.keys (s+1)) rfl,by simpa [prepend] using cnt⟩
  | @idle d w rest ih =>
    obtain ⟨e,cnt⟩ := ih (s+1)
    exact ⟨prepend e .idle (e.keys (s+1)) rfl,by simpa [prepend] using cnt⟩

theorem Balanced.execution {w : List Command} (valid : Balanced 0 w) :
    ∃ E : FiniteRun, E.length=w.length ∧ ∀i (hi : i<w.length), (E.op i).command=w[i] := by
  obtain ⟨e,count⟩ := label_tail valid 0
  let E : FiniteRun := ⟨w.length,e.op,e.keys,List.length_eq_zero_iff.mp count,
    fun t=>e.edit t (Nat.zero_le _),fun t h=>e.finish t (by simpa using h)⟩
  exact ⟨E,rfl,fun i hi=>by simpa [E] using e.code i hi⟩

/-- Every balanced, unlabeled, empty-to-empty word has the literal physical
Calendar and its certified per-key record dynamics. Only legality is supplied. -/
theorem Balanced.has_arm {w : List Command} (valid : Balanced 0 w) :
    ∃ A : Arm, A.keys 0=[] ∧ (∀t, w.length≤t → A.keys t=[]) ∧
      ∀i (hi : i<w.length), (A.op i).command=w[i] := by
  obtain ⟨E,len,code⟩ := valid.execution
  exact ⟨E.arm,E.start,fun t hi=>(E.finish t (len ▸ hi)).2,code⟩

end DequeArm

namespace DequeArm
open DequeHeights

def Command.step (t : Nat) (cmd : Command) (xs : List Int) : List Int :=
  match cmd with
  | .idle => xs
  | .push => (t:Int)::xs
  | .near => (scan t xs).tail
  | .far cut => (scanFrom t cut xs.reverse).reverse

def Command.cost (t : Nat) (cmd : Command) (xs : List Int) : Nat :=
  match cmd with
  | .idle => 0
  | .push => 1
  | .near => (scan t xs).count (t:Int)
  | .far cut => (scanFrom t cut xs.reverse).count (t:Int)

def wordRun (start : Nat) (xs : List Int) : List Command → List Int
  | [] => xs
  | c::cs => wordRun (start+1) (c.step start xs) cs

def wordCost (start : Nat) (xs : List Int) : List Command → Nat
  | [] => 0
  | c::cs => c.cost start xs + wordCost (start+1) (c.step start xs) cs

theorem wordRun_append (w v : List Command) (s : Nat) (xs : List Int) :
    wordRun s xs (w++v) = wordRun (s+w.length) (wordRun s xs w) v := by
  induction w generalizing s xs with
  | nil => simp [wordRun]
  | cons c w ih =>
    simp only [List.cons_append,wordRun,List.length_cons,ih]
    congr 1; omega

theorem Arm.profile_step (A : Arm) (t : Nat) :
    (A.op t).command.step t (A.profile t) = A.profile (t+1) := by
  have ed := A.edit t
  cases h : A.op t with
  | near =>
    simp only [h] at ed
    change (scan t (A.profile t)).tail=_
    rw [A.near_painted h]
    simp [Arm.painted,Arm.profile,ed]
  | far cut =>
    simp only [h] at ed
    change (scanFrom t cut (A.profile t).reverse).reverse=_
    rw [A.far_painted h]
    simp [Arm.painted,Arm.profile,ed]
  | idle =>
    simp only [h] at ed
    have quiet := A.quiet_painted (t:=t) (by
      rintro x (hn | ⟨k,hf,_⟩)
      · have dir := hn.1; rw [h] at dir; contradiction
      · rw [h] at hf; contradiction)
    change A.profile t=_
    simpa [Arm.painted,Arm.profile,ed] using quiet.symm
  | push x =>
    simp only [h] at ed
    have quiet := A.quiet_painted (t:=t) (by
      rintro y (hn | ⟨k,hf,_⟩)
      · have dir := hn.1; rw [h] at dir; contradiction
      · rw [h] at hf; contradiction)
    change (t:Int)::A.profile t=_
    have bounds := A.height_bounds x (t+1)
    have birth := ed.1
    have val : A.before x (t+1)=t := by omega
    change (t:Int)::A.profile t = (A.keys (t+1)).map _
    rw [ed.2.2,List.map_cons,val]
    exact congrArg (List.cons (t:Int)) quiet.symm

theorem Arm.cost_step (A : Arm) (t : Nat) : (A.op t).command.cost t (A.profile t) =
    match A.op t with | .push _ => 1 | .idle => 0 | .near | .far _ => (A.hits t).length := by
  cases h : A.op t with
  | idle | push _ => rfl
  | near =>
    change (scan t (A.profile t)).count (t:Int)=_
    rw [A.near_painted h,A.painted_contacts]
  | far cut =>
    change (scanFrom t cut (A.profile t).reverse).count (t:Int)=_
    rw [←List.count_reverse, A.far_painted h,A.painted_contacts]

theorem Arm.profile_run (A : Arm) (t : Nat) (w : List Command)
    (code : ∀i (hi : i<w.length), (A.op (t+i)).command=w[i]) :
    wordRun t (A.profile t) w = A.profile (t+w.length) := by
  induction w generalizing t with
  | nil => simp [wordRun]
  | cons c cs ih =>
    have head : (A.op t).command=c := by have hh := code 0 (by simp); exact hh
    change wordRun (t+1) (Command.step t c (A.profile t)) cs = _
    rw [←head,A.profile_step]
    have tail := ih (t+1) (by
      intro i hi
      have eq := code (i+1) (by simp; omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using eq)
    simpa [Nat.add_assoc,Nat.add_comm 1 cs.length] using tail

theorem Arm.cost_run (A : Arm) (t : Nat) (w : List Command)
    (code : ∀i (hi : i<w.length), (A.op (t+i)).command=w[i]) :
    wordCost t (A.profile t) w =
      ((List.range w.length).map (fun i => (A.op (t+i)).command.cost (t+i) (A.profile (t+i)))).sum := by
  induction w generalizing t with
  | nil => simp [wordCost]
  | cons c cs ih =>
    have head : (A.op t).command=c := by have hh := code 0 (by simp); exact hh
    have tail := ih (t+1) (by
      intro i hi
      have eq := code (i+1) (by simp; omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using eq)
    simp only [wordCost,←head,A.profile_step,tail,List.length_cons,List.range_succ_eq_map,
      List.map_cons,List.map_map,List.sum_cons,Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro i _
    simp [Nat.add_assoc,Nat.add_comm 1 i]

end DequeArm
