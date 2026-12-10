import Geometry.TwoShoreBase
import Geometry.ArmProgram
import Heights.Replay

/-! Split a genuine physical deque at its protected gap. The far command gets
exactly the maximum reached on the other shore in the pre-deletion profile.
Clock normalization is kept separate from the split. -/
namespace DequeTwoShore
open DequeHeights DequeArm

/-- Continue the running maximum through the already scanned prefix. -/
private def exitHeight (b : Int) : List Int → Int
  | [] => b
  | x::xs => exitHeight (if b<x then x else b) xs

private theorem scanFrom_append (s b : Int) (xs ys : List Int) :
    scanFrom s b (xs++ys) = scanFrom s b xs ++ scanFrom s (exitHeight b xs) ys := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => by_cases lt : b<x <;> simp [scanFrom,exitHeight,lt,ih]

def exitNear : List Int → Int
  | [] => -1
  | x::xs => exitHeight x xs

private theorem exitHeight_lt (b v : Int) (xs : List Int) :
    exitHeight b xs<v ↔ b<v ∧ ∀x∈xs,x<v := by
  induction xs generalizing b with
  | nil => simp [exitHeight]
  | cons x xs ih =>
    by_cases lt : b<x
    · rw [exitHeight,ite_eq_left lt,ih]
      simp only [List.forall_mem_cons]
      exact ⟨fun h=>⟨by omega, h.1, h.2⟩,fun h=>h.2⟩
    · rw [exitHeight,ite_eq_right lt,ih]
      simp only [List.forall_mem_cons]
      exact ⟨fun h=>⟨h.1, by omega, h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩

/-- At a genuine own-side pop the cross-shore cutoff is precisely the old
maximum of the entire serving shore, without tie-breaking. -/
theorem exitNear_lt {xs : List Int} (live : xs≠[]) (v : Int) :
    exitNear xs<v ↔ ∀x∈xs,x<v := by
  cases xs with
  | nil => contradiction
  | cons x xs => simp [exitNear,exitHeight_lt]

private theorem scan_append (s : Int) (xs ys : List Int) (live : xs≠[]) :
    scan s (xs++ys) = scan s xs ++ scanFrom s (exitNear xs) ys := by
  cases xs with
  | nil => contradiction
  | cons x xs => simp [scan,scanFrom_append,exitNear]

private theorem from_length (s b : Int) (xs : List Int) :
    (scanFrom s b xs).length=xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => by_cases lt : b<x <;> simp [scanFrom,lt,ih]

private theorem near_length (s : Int) (xs : List Int) : (scan s xs).length=xs.length := by
  cases xs <;> simp [scan,from_length]

private theorem tail_append {xs : List Int} (ys : List Int) (h : xs≠[]) :
    (xs++ys).tail=xs.tail++ys := by cases xs <;> simp_all

private theorem near_ne (s : Int) {xs : List Int} (h : xs≠[]) : scan s xs≠[] := by
  cases xs <;> simp_all [scan]

/-- Unit admission count is separate from scans of current keys. -/
def Command.admission : Command → Nat
  | .push => 1
  | _ => 0

def admissions (w : List Command) : Nat := (w.map Command.admission).sum

private def commands (op : Operation) (l r : List Int) : Command × Command :=
  match op with
  | .pushL => (.push,.idle)
  | .pushR => (.idle,.push)
  | .popL => (.near,.far (exitNear l))
  | .popR => (.far (exitNear r),.near)

private structure RowData (op : Operation) (s u : Shores) (l r : List Int) (t : Nat) where
  leftLen : ((commands op l r).1.step t l).length=u.1
  rightLen : ((commands op l r).2.step t r).length=u.2
  state : heightStep t op (l++r.reverse) =
    (commands op l r).1.step t l ++ ((commands op l r).2.step t r).reverse
  cost : heightCost t op (l++r.reverse) =
    (commands op l r).1.cost t l + (commands op l r).2.cost t r
  balance : ∀a b, Balanced u.1 a → Balanced u.2 b →
    Balanced s.1 ((commands op l r).1::a) ∧ Balanced s.2 ((commands op l r).2::b)

private theorem row_data {s u op} (row : StackStep s op u) (l r : List Int) (t : Nat)
    (hl : l.length=s.1) (hr : r.length=s.2) : RowData op s u l r t := by
  cases row with
  | pushL a b =>
    exact ⟨by simpa [commands,Command.step] using congrArg Nat.succ hl, hr, rfl, rfl,
      fun _ _ h k=>⟨.push h,.idle k⟩⟩
  | pushR a b =>
    exact ⟨hl,by simpa [commands,Command.step] using congrArg Nat.succ hr,
      by simp [commands,Command.step,heightStep,List.append_assoc],rfl,
      fun _ _ h k=>⟨.idle h,.push k⟩⟩
  | popL a b =>
    have nonempty : l≠[] := by intro e; simp [e] at hl
    have split := scan_append (t:Int) l r.reverse nonempty
    refine ⟨?_,?_,?_,?_,fun _ _ h k=>⟨.near h,.far _ k⟩⟩
    · simpa [commands,Command.step,near_length] using congrArg Nat.pred hl
    · simpa [commands,Command.step,from_length] using hr
    · simp [commands,Command.step,heightStep,split,tail_append _ (near_ne t nonempty)]
    · simp [commands,Command.cost,heightCost,split,List.count_append]
  | popR a b =>
    have nonempty : r≠[] := by intro e; simp [e] at hr
    have split := scan_append (t:Int) r l.reverse nonempty
    refine ⟨?_,?_,?_,?_,fun _ _ h k=>⟨.far _ h,.near k⟩⟩
    · simpa [commands,Command.step,from_length] using hl
    · simpa [commands,Command.step,near_length] using congrArg Nat.pred hr
    · simp [commands,Command.step,heightStep,split,tail_append _ (near_ne t nonempty)]
    · simp [commands,Command.cost,heightCost,split,List.count_append,Nat.add_comm]

/-- Consecutive row dates starting at the indicated chronological index. -/
def numbered (start : Nat) : List Operation → Program
  | [] => []
  | op::ops => ((start:Int),op)::numbered (start+1) ops

private theorem split_words {s endState ops} (run : StackRun s ops endState) (finish : endState=(0,0))
    (t : Nat) (l r : List Int) (hl : l.length=s.1) (hr : r.length=s.2) :
    ∃ a b : List Command, a.length=ops.length ∧ b.length=ops.length ∧
      Balanced s.1 a ∧ Balanced s.2 b ∧ admissions a + admissions b≤ops.length ∧
      heightRunCost (l++r.reverse) (numbered t ops)=wordCost t l a+wordCost t r b := by
  induction run generalizing t l r with
  | nil =>
    subst_vars
    exact ⟨[],[],rfl,rfl,.done,.done,Nat.le_refl _,rfl⟩
  | @cons s mid endState op ops row later ih =>
    obtain ⟨ll,rr,st,ct,bal⟩ := row_data row l r t hl hr
    obtain ⟨a,b,la,lb,ba,bb,count,eq⟩ := ih finish (t+1) _ _ ll rr
    obtain ⟨b1,b2⟩ := bal a b ba bb
    refine ⟨(commands op l r).1::a,(commands op l r).2::b,by simp [la],by simp [lb],b1,b2,?_,?_⟩
    · cases op <;> simp [commands,admissions,Command.admission] at count ⊢ <;> omega
    · simp only [numbered,heightRunCost,wordCost,st,ct,eq]
      omega

/-- Re-clock without changing any membership test, including ties. -/
private def clockPair (start : Nat) : Program → DequeNormalization.Clocks
  | [] => []
  | (x,op)::p => (x,(start:Int),op)::clockPair (start+1) p

private theorem first_clock (s : Nat) (p : Program) :
    DequeNormalization.firstClock (clockPair s p)=p := by
  induction p generalizing s with
  | nil => rfl
  | cons row p ih =>
    obtain ⟨x,op⟩ := row
    exact congrArg (List.cons (x,op)) (ih (s+1))

private theorem second_clock (s : Nat) (p : Program) :
    DequeNormalization.secondClock (clockPair s p)=numbered s (p.map Prod.snd) := by
  induction p generalizing s with
  | nil => rfl
  | cons row p ih =>
    obtain ⟨x,op⟩ := row
    exact congrArg (List.cons ((s:Int),op)) (ih (s+1))

private theorem from_bound (t b : Int) (xs : List Int) (h : ∀x∈xs,x≤t) :
    ∀x∈scanFrom t b xs,x≤t := by
  induction xs generalizing b with
  | nil => simp [scanFrom]
  | cons x xs ih =>
    have head := h _ List.mem_cons_self
    have tail : ∀z∈xs,z≤t := fun z m=>h _ (List.mem_cons_of_mem _ m)
    by_cases lt : b<x
    · simpa [scanFrom,lt] using ih x tail
    · simpa [scanFrom,lt,head] using ih b tail

private theorem scan_bound (t : Int) (xs : List Int) (h : ∀x∈xs,x≤t) :
    ∀x∈scan t xs,x≤t := by
  cases xs with
  | nil => simp [scan]
  | cons x xs =>
    have tail := from_bound t x xs (fun z m=>h _ (List.mem_cons_of_mem _ m))
    simpa [scan] using tail

private theorem step_bound (t : Int) (xs : List Int) (op : Operation) (h : ∀x∈xs,x≤t) :
    ∀x∈heightStep t op xs,x≤t := by
  cases op with
  | pushL => simpa [heightStep] using h
  | pushR =>
    intro x hx
    rcases List.mem_append.mp hx with old | last
    · exact h _ old
    · obtain rfl := List.mem_singleton.mp last; omega
  | popL => exact fun x hx=>(scan_bound t xs h) _ (List.mem_of_mem_tail hx)
  | popR =>
    have rev : ∀x∈xs.reverse,x≤t := by simpa using h
    exact fun x hx=>(scan_bound t xs.reverse rev) _ (List.mem_of_mem_tail (List.mem_reverse.mp hx))

private theorem numbered_fresh (s : Nat) (xs : List Int) (ops : List Operation)
    (low : ∀x∈xs,x<(s:Int)) : Fresh xs (numbered s ops) := by
  induction ops generalizing s xs with
  | nil => trivial
  | cons op ops ih =>
    refine ⟨low,ih (s+1) _ ?_⟩
    intro x hx
    have := step_bound s xs op (fun x m=>Int.le_of_lt (low x m)) x hx
    omega

/-- Exact coupling of the original clocked deque with the two command words.
The far probes have their physical cutoffs and admissions occur only once. -/
theorem clocked_words (p : Program) (fresh : Fresh [] p)
    (owned : StackRun (0,0) (p.map Prod.snd) (0,0)) :
    ∃ a b : List Command, a.length=p.length ∧ b.length=p.length ∧
      Balanced 0 a ∧ Balanced 0 b ∧ admissions a + admissions b≤p.length ∧
      heightRunCost [] p=wordCost 0 [] a+wordCost 0 [] b := by
  obtain ⟨a,b,la,lb,ba,bb,count,eq⟩ := split_words owned rfl 0 [] [] rfl rfl
  have fx : Fresh [] (DequeNormalization.firstClock (clockPair 0 p)) := by rwa [first_clock]
  have fy : Fresh [] (DequeNormalization.secondClock (clockPair 0 p)) := by
    rw [second_clock]; exact numbered_fresh _ _ _ (by simp)
  have cost := DequeNormalization.height_replay [] [] (clockPair 0 p) rfl fx fy
  rw [first_clock,second_clock] at cost
  exact ⟨a,b,by simpa using la,by simpa using lb,ba,bb,by simpa using count,cost.trans eq⟩

end DequeTwoShore

/-- Any fresh-stamp scan from a nonempty serving arm enters its far arm with
the maximum of the complete old serving profile, also for signed initial heights. -/
theorem DequeTwoShore.scan_split_at_gap (s : Int) (serving other : List Int) (live : serving≠[]) :
    DequeHeights.scan s (serving++other)=DequeHeights.scan s serving ++
      DequeHeights.scanFrom s (DequeTwoShore.exitNear serving) other :=
  DequeTwoShore.scan_append s serving other live
