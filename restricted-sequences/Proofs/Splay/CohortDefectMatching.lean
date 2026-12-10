import Splay.Relaxed

/-! A true source is removed first. Among the remaining roots a hole survives
alone; each disjoint adjacent pair retains its first root. The bits below are
precisely the keep/loss indicators, in their original chronological order. -/
namespace SplayDefect

inductive Matching : List Bool → Nat → Prop
  | empty : Matching [] 0
  | hole {bits d} (old : Matching bits d) : Matching (true::bits) (d+1)
  | pair {bits d} (old : Matching bits d) : Matching (true::false::bits) d

def excess : List Bool → Int
  | [] => 0
  | true::bs => 1+excess bs
  | false::bs => -1+excess bs

theorem excess_append (xs ys : List Bool) : excess (xs++ys)=excess xs+excess ys := by
  induction xs with
  | nil => simp [excess]
  | cons x xs ih => cases x <;> simp [excess,ih] <;> omega

theorem excess_count (xs : List Bool) :
    excess xs=2*((xs.count true : Nat):Int)-(xs.length:Int) := by
  induction xs with
  | nil => simp [excess]
  | cons x xs ih => cases x <;> simp [excess,ih] <;> omega

theorem Matching.prefix {bs d} (m : Matching bs d) (n : Nat) :
    0≤excess (bs.take n) ∧ excess (bs.take n) ≤ (d:Int)+1 := by
  induction m generalizing n with
  | empty => simp [excess]
  | hole old ih =>
    cases n with
    | zero => simp [excess] <;> omega
    | succ k =>
      have h:=ih k
      simp only [List.take_succ_cons,excess]; omega
  | pair old ih =>
    cases n with
    | zero => simp [excess] <;> omega
    | succ k =>
      cases k with
      | zero => simp [excess] <;> omega
      | succ k =>
        have h:=ih k
        simp only [List.take_succ_cons,excess]; omega

/-- Counting the mandatory source as a loss is valid even if the observed
cohort starts or ends inside a physical pair. The single extra root in the
bound is the right endpoint whose mate is outside the cohort. -/
theorem Matching.window {bs pre xs post : List Bool} {d : Nat} (m : Matching bs d)
    (split : false::bs=pre++xs++post) : 2*xs.count true ≤ xs.length+d+1 := by
  have bounds (n : Nat) : -1≤excess ((false::bs).take n) ∧ excess ((false::bs).take n)≤d := by
    cases n with
    | zero => simp [excess] <;> omega
    | succ k => have h:=m.prefix k; simp only [List.take_succ_cons,excess]; omega
  have a:= (bounds pre.length).1
  have b:= (bounds (pre++xs).length).2
  rw [split,List.append_assoc,List.take_left] at a
  rw [split,List.take_left,excess_append,excess_count xs] at b
  omega

theorem Matching.idle_window {bs pre xs post : List Bool} {d : Nat} (m : Matching bs d)
    (split : false::bs=pre++xs++post) (idle : xs.count true=xs.length) : xs.length≤d+1 := by
  have h:=m.window split; omega

end SplayDefect

namespace DequeSplay.Relaxed.SpineMatch

def survivorMask : SpineMatch → List Bool
  | .done => []
  | .single _ _ m => true :: m.survivorMask
  | .pair _ _ _ _ m => true :: false :: m.survivorMask

def retain : List Bool → List Nat → List Nat
  | true::bs,x::xs => x::retain bs xs
  | false::bs,_::xs => retain bs xs
  | _,_ => []

theorem survivorMask_spec (m : SpineMatch) :
    SplayDefect.Matching m.survivorMask m.singles ∧
    m.survivorMask.length=m.before.roots.length ∧
    retain m.survivorMask m.before.roots=m.after.roots := by
  induction m with
  | done => exact ⟨.empty,rfl,rfl⟩
  | single x X m ih => exact ⟨.hole ih.1,by simp [survivorMask,before,Forest.roots,ih.2.1],
      by simp [retain,survivorMask,before,after,Forest.roots,ih.2.2]⟩
  | pair x X y Y m ih => exact ⟨.pair ih.1,by simp [survivorMask,before,Forest.roots,ih.2.1],
      by simp [retain,survivorMask,before,after,Forest.roots,ih.2.2]⟩

end DequeSplay.Relaxed.SpineMatch
