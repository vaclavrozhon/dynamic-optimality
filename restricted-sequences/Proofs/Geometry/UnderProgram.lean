import Geometry.UnderArm
import Geometry.ArmProgram

/-! Executing an initially empty finite static under-threshold stack. The
caller supplies only the commands. A near request is capped at the old
height of its removed source, so this executes every admissible cutoff. -/
namespace DequeUnder
open DequeHeights
attribute [local instance] Classical.propDecidable

inductive Command where
  | idle | push | near (cut : Int) | far (cut : Int)
  deriving DecidableEq, Repr

def Op.command : Op → Command
  | .idle => .idle
  | .push _ => .push
  | .near k => .near k
  | .far k => .far k

def Command.erase : Command → DequeArm.Command
  | .idle => .idle
  | .push => .push
  | .near _ => .near
  | .far k => .far k

def Command.cut : Command → Int
  | .near k => k
  | _ => -1

def Command.clip (c : Command) (source : Int) : Command :=
  match c with | .near k => .near (min k source) | _ => c

def interpret (op : DequeArm.Op) (requested old : Int) : Op :=
  match op with
  | .idle => .idle
  | .push x => .push x
  | .near => .near (min requested old)
  | .far k => .far k

def StaticOrder (w : List Command) : Prop :=
  ∀ i j (hi : i<w.length) (hj : j<w.length) k, w[i]=.near k → w[j]=.push → j<i

def Balanced (d : Nat) (w : List Command) := DequeArm.Balanced d (w.map Command.erase)

namespace Finite
variable (E : DequeArm.FiniteRun) (req : Nat→Int)

noncomputable def heights : Nat → Nat → Nat
  | 0 => E.birth
  | t+1 =>
    let old := heights t
    fun x => if TouchAt (fun s=>interpret (E.op s) (req s) (old s)) E.birth (fun y _=>old y) x t
      then t else old x

def NoLatePush := ∀ {t b x}, E.op t=.near → E.op b=.push x → b<t

noncomputable def arm (static : NoLatePush E) : Arm where
  op t := interpret (E.op t) (req t) (heights E req t t)
  birth := E.birth
  keys := E.keys
  before x t := heights E req t x
  inventory := E.active
  sorted t := (E.sorted_future t).1
  edit t := by
    have ed := E.edit t
    cases op : E.op t with
    | push x => exact ⟨E.birth_of_push op,(E.push_dates op).1,by simpa [DequeArm.Edit,op] using ed⟩
    | idle | far _ => simpa [interpret,DequeArm.Edit,op] using ed
    | near => exact ⟨by simpa [DequeArm.Edit,op] using ed,Int.min_le_right ..⟩
  static := by
    intro t b k x near push
    have n : E.op t=.near := by cases e : E.op t <;> simp_all [interpret]
    have p : E.op b=.push x := by cases e : E.op b <;> simp_all [interpret]
    exact static n p
  initial _ := rfl
  update x t := by
    change (if TouchAt _ _ _ x t then _ else _) = (if TouchAt _ _ _ x t then _ else _)
    rfl

private theorem code_eq {o : DequeArm.Op} {c : Command} (code : o.command=c.erase) (h : Int) :
    (interpret o c.cut h).command=c.clip h := by
  cases o <;> cases c <;> simp_all [interpret,DequeArm.Op.command,Command.erase,Command.cut,Op.command,Command.clip]

end Finite

theorem has_arm {w : List Command} (balanced : Balanced 0 w) (order : StaticOrder w) :
    ∃ A : Arm, A.keys 0=[] ∧ (∀ t, w.length≤t → A.keys t=[]) ∧
      ∀ i (hi : i<w.length), (A.op i).command=w[i].clip ((A.profile i).headD 0) := by
  obtain ⟨E,len,code⟩ := DequeArm.Balanced.execution balanced
  have eLen : E.length=w.length := by simpa using len
  have source (i) (hi:i<w.length) : (E.op i).command=w[i].erase :=
    (code i (by simpa using hi)).trans (List.getElem_map Command.erase)
  have stat : Finite.NoLatePush E := by
    intro t b x near push
    have ht : t<w.length := by
      apply Classical.byContradiction
      intro no
      have := (E.finish t (by omega)).1
      simp_all
    have hb : b<w.length := by
      apply Classical.byContradiction
      intro no
      have := (E.finish b (by omega)).1
      simp_all
    have near' := source t ht
    have push' := source b hb
    rw [near] at near'; rw [push] at push'
    have hn : ∃k,w[t]=.near k := by
      cases hw:w[t] <;> simp [hw,Command.erase,DequeArm.Op.command] at near' ⊢
    have hp : w[b]=.push := by
      cases hw:w[b] <;> simp [hw,Command.erase,DequeArm.Op.command] at push' ⊢
    obtain ⟨k,hk⟩ := hn
    exact order t b ht hb k hk hp
  let req := fun (i : Nat)=> ((w[i]?).map Command.cut).getD (-1)
  let A := Finite.arm E req stat
  refine ⟨A,E.start,fun t ht=>(E.finish t (by omega)).2,?_⟩
  intro i hi
  have reqEq : req i=w[i].cut := by simp [req,hi]
  have eq := Finite.code_eq (source i hi) (A.before i i)
  change (interpret (E.op i) (req i) (A.before i i)).command=_
  rw [reqEq,eq]
  cases e:w[i] with
  | idle | push | far _ => simp [Command.clip]
  | near cut =>
    have op : E.op i=.near := by
      have h := source i hi
      rw [e] at h
      cases he:E.op i <;> simp [he,Command.erase,DequeArm.Op.command] at h ⊢
    have ed := E.edit i
    rw [op] at ed
    change E.keys i=i::E.keys (i+1) at ed
    change _ = (Command.near cut).clip (((E.keys i).map (fun x=>(A.before x i : Int))).headD 0)
    rw [ed,List.map_cons,List.headD_cons]

/-- A near step includes the deleted source in its cost, then paints the
strict records of the old suffix surviving that deletion. -/
def Command.step (t : Nat) (cmd : Command) (xs : List Int) : List Int :=
  match cmd with
  | .idle => xs
  | .push => (t:Int)::xs
  | .near k => scanFrom t (min k (xs.headD 0)) xs.tail
  | .far k => (scanFrom t k xs.reverse).reverse

def Command.cost (t : Nat) (cmd : Command) (xs : List Int) : Nat :=
  match cmd with
  | .idle => 0
  | .push => 1
  | .near k => 1+(scanFrom t (min k (xs.headD 0)) xs.tail).count (t:Int)
  | .far k => (scanFrom t k xs.reverse).count (t:Int)

def wordRun (start : Nat) (xs : List Int) : List Command → List Int
  | [] => xs
  | c::cs => wordRun (start+1) (c.step start xs) cs

def wordCost (start : Nat) (xs : List Int) : List Command → Nat
  | [] => 0
  | c::cs => c.cost start xs + wordCost (start+1) (c.step start xs) cs

end DequeUnder

namespace DequeUnder
open DequeHeights

@[simp] theorem clipped_step (c : Command) (t : Nat) (xs : List Int) :
    (c.clip (xs.headD 0)).step t xs = c.step t xs := by
  cases c <;> simp [Command.clip,Command.step,Int.min_assoc]

@[simp] theorem clipped_cost (c : Command) (t : Nat) (xs : List Int) :
    (c.clip (xs.headD 0)).cost t xs = c.cost t xs := by
  cases c <;> simp [Command.clip,Command.cost,Int.min_assoc]

private theorem Arm.near_head {A : Arm} {t : Nat} {cut : Int} (h : A.op t=.near cut) :
    (A.profile t).headD 0=(A.before t t : Int) ∧ cut≤(A.before t t : Int) := by
  have ed := A.edit t
  simp only [h] at ed
  exact ⟨by simp [Arm.profile,ed.1],ed.2⟩

theorem Arm.profile_step (A : Arm) (t : Nat) :
    (A.op t).command.step t (A.profile t)=A.profile (t+1) := by
  have ed := A.edit t
  cases h : A.op t with
  | near cut =>
    obtain ⟨head,bound⟩ := A.near_head h
    change scanFrom t (min cut ((A.profile t).headD 0)) (A.profile t).tail=_
    rw [head,Int.min_eq_left bound,A.near_painted h]
  | far cut =>
    simp only [h] at ed
    change (scanFrom t cut (A.profile t).reverse).reverse=_
    rw [A.far_painted h]
    simp [Arm.painted,Arm.profile,ed]
  | idle =>
    simp only [h] at ed
    have quiet := A.quiet_painted (t:=t) (by
      rintro x (⟨k,hn,_⟩ | ⟨k,hf,_⟩) <;> simp_all)
    change A.profile t=_
    simpa [Arm.painted,Arm.profile,ed] using quiet.symm
  | push x =>
    simp only [h] at ed
    have quiet := A.quiet_painted (t:=t) (by
      rintro x (⟨k,hn,_⟩ | ⟨k,hf,_⟩) <;> simp_all)
    change (t:Int)::A.profile t=_
    have bounds := A.height_bounds x (t+1)
    have birth := ed.1
    have val : A.before x (t+1)=t := by omega
    change (t:Int)::A.profile t = (A.keys (t+1)).map _
    rw [ed.2.2,List.map_cons,val]
    exact congrArg (List.cons (t:Int)) quiet.symm

theorem Arm.cost_step (A : Arm) (t : Nat) : (A.op t).command.cost t (A.profile t) ≤
    (A.hits t).length+1 := by
  have ed := A.edit t
  cases h : A.op t with
  | idle | push _ => simp [Op.command,Command.cost]
  | far cut =>
    change (scanFrom t cut (A.profile t).reverse).count (t:Int)≤_
    rw [←List.count_reverse, A.far_painted h,A.painted_contacts]
    omega
  | near cut =>
    obtain ⟨head,bound⟩ := A.near_head h
    have stale := A.source_stale h
    simp only [h] at ed
    change 1+(scanFrom t (min cut ((A.profile t).headD 0)) (A.profile t).tail).count (t:Int)≤_
    rw [head,Int.min_eq_left bound,A.near_painted h,←A.painted_contacts]
    have tail : A.painted t=(A.before t (t+1):Int)::A.profile (t+1) := by
      simp [Arm.painted,Arm.profile,ed.1]
    rw [tail,List.count_cons_of_ne (by omega)]
    omega

theorem wordRun_append (w v : List Command) (s : Nat) (xs : List Int) :
    wordRun s xs (w++v)=wordRun (s+w.length) (wordRun s xs w) v := by
  induction w generalizing s xs with
  | nil => simp [wordRun]
  | cons c w ih =>
    simp only [List.cons_append,wordRun,List.length_cons,ih]
    congr 1; omega

theorem wordCost_append (w v : List Command) (s : Nat) (xs : List Int) :
    wordCost s xs (w++v)=wordCost s xs w+wordCost (s+w.length) (wordRun s xs w) v := by
  induction w generalizing s xs with
  | nil => simp [wordCost,wordRun]
  | cons c w ih =>
    simp only [List.cons_append,wordCost,wordRun,List.length_cons,ih,Nat.add_assoc,Nat.add_comm 1]

theorem Arm.cost_run (A : Arm) (t : Nat) (w : List Command)
    (code : ∀i (hi : i<w.length), (A.op (t+i)).command=w[i].clip ((A.profile (t+i)).headD 0)) :
    wordCost t (A.profile t) w ≤ w.length+((List.range w.length).map (fun i=>(A.hits (t+i)).length)).sum := by
  induction w generalizing t with
  | nil => simp [wordCost]
  | cons c cs ih =>
    have head : (A.op t).command=c.clip ((A.profile t).headD 0) := by have h := code 0 (by simp); exact h
    have run : c.step t (A.profile t)=A.profile (t+1) := by rw [←clipped_step c,←head,A.profile_step]
    have paid := A.cost_step t
    rw [head,clipped_cost] at paid
    have tail := ih (t+1) (by
      intro i hi
      have eq := code (i+1) (by simp; omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using eq)
    simp only [wordCost,run,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,
      Nat.add_zero,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1] at tail ⊢
    omega

end DequeUnder
