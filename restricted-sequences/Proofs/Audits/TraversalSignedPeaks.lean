import Audits.TraversalSignedRows

/-! For each positive outward transition, reserve its following inward
transition. The reserved intervals are spatially separated by positive
outward sites, even when rows contain any number of zero-weight sites. -/
namespace DequeSignedRows

def rising (a b : Site) : Bool := !a.rightward && b.rightward && (0<a.old+b.old)
def falling (a b : Site) : Bool := a.rightward && !b.rightward

def carry (has : Bool) (a b : Site) : Bool := if falling a b then false else rising a b || has
def unpaid (has : Bool) (a b : Site) : Bool := has && falling a b && decide (a.later+b.later<2)

def badPairs (pending : Bool) (a : Site) : List Site→List (Site×Site)
  | [] => []
  | b::ys =>
    let tail := badPairs (carry pending a b) b ys
    if unpaid pending a b then (a,b)::tail else tail

def finished (pending : Bool) (a : Site) : List Site→Bool
  | [] => pending
  | b::ys => finished (carry pending a b) b ys

def steps (a : Site) : List Site→List (Site×Site)
  | [] => []
  | b::ys => (a,b)::steps b ys

def debit (b : Bool) : Int := if b then 2 else 0

private theorem carry_ok {pending : Bool} {a b : Site}
    (ok : pending=true → a.rightward=true) : carry pending a b=true → b.rightward=true := by
  cases a with | mk i r o n =>
    cases b with | mk j s p m =>
      cases pending <;> cases r <;> cases s <;> simp [carry,falling,rising] at *

private theorem settle_edge {pending : Bool} {a b : Site}
    (ok : pending=true → a.rightward=true) (oa : a.old≤1) (ob : b.old≤1) :
    outward (a,b)+debit pending≤inward (a,b)+debit (carry pending a b)+debit (unpaid pending a b) := by
  cases a with | mk i r o n =>
    cases b with | mk j s p m =>
      cases r <;> cases s <;> cases pending <;>
        simp [outward,inward,debit,carry,unpaid,rising,falling] at * <;>
        (try split) <;> simp_all <;> omega

theorem settle (pending : Bool) (a : Site) (xs : List Site)
    (ok : pending=true → a.rightward=true) (small : ∀s∈a::xs,s.old≤1) :
    total (steps a xs) outward+debit pending ≤
      total (steps a xs) inward + 2*((badPairs pending a xs).length:Int)+debit (finished pending a xs) := by
  induction xs generalizing pending a with
  | nil => simp [steps,total,badPairs,finished]
  | cons b ys ih =>
    have e:=settle_edge ok (small _ (by simp)) (small b (by simp))
    have tail:=ih (carry pending a b) b (carry_ok ok)
      (fun s h=>small s (List.mem_cons_of_mem _ h))
    simp only [steps,total,List.map_cons,List.sum_cons,finished,badPairs] at *
    have d0 : debit false=0:=rfl
    have d1 : debit true=2:=rfl
    cases c : unpaid pending a b <;>
      simp only [c,d0,d1,Bool.false_eq_true,ite_false,ite_true,List.length_cons,Int.natCast_succ] at e ⊢ <;> omega

theorem steps_last (start stop : Site) (xs : List Site) :
    steps start (xs++[stop])=edges start stop xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => simp [steps,edges,ih]

theorem finish_needs_positive {a : Site} {xs : List Site}
    (remaining : finished false a xs=true) :
    ∃y∈a::xs,0<y.old := by
  induction xs generalizing a with
  | nil => contradiction
  | cons b xs ih =>
    by_cases hit : rising a b=true
    · have pos : 0<a.old+b.old := by simpa [rising] using (of_decide_eq_true ((Bool.and_eq_true_iff.mp hit).2))
      by_cases x : 0<a.old
      · exact ⟨a,by simp,x⟩
      · exact ⟨b,by simp,by omega⟩
    · have step : carry false a b=false := by simp [carry,hit]
      have one : finished false b xs=true := by simpa [finished,step] using remaining
      obtain ⟨y,m,h⟩:=ih one
      exact ⟨y,List.mem_cons_of_mem _ m,h⟩

theorem bad_is_inward {a : Site} {pending : Bool} {xs : List Site} {e : Site×Site}
    (m : e∈badPairs pending a xs) : e∈steps a xs ∧ falling e.1 e.2=true ∧ e.1.later+e.2.later<2 := by
  induction xs generalizing a pending with
  | nil => contradiction
  | cons b xs ih =>
    by_cases flag : unpaid pending a b=true
    · simp only [badPairs,flag,ite_true,List.mem_cons] at m
      rcases m with eq|tail
      · subst e
        have facts:=Bool.and_eq_true_iff.mp flag
        exact ⟨by simp [steps],(Bool.and_eq_true_iff.mp facts.1).2,of_decide_eq_true facts.2⟩
      · obtain ⟨mv,h⟩:=ih tail
        exact ⟨List.mem_cons_of_mem _ mv,h⟩
    · have tail : e∈badPairs (carry pending a b) b xs := by simpa [badPairs,flag] using m
      obtain ⟨mv,h⟩:=ih tail
      exact ⟨List.mem_cons_of_mem _ mv,h⟩

def byRank (a b : Site) := a.rank≤b.rank

private theorem lower_rank {a : Site} {xs : List Site}
    (ord : (a::xs).Pairwise byRank) {y : Site} (hy : y∈a::xs) : a.rank≤y.rank := by
  rcases List.mem_cons.mp hy with rfl|tail
  · exact Nat.le_refl _
  · exact (List.pairwise_cons.mp ord).1 y tail

theorem step_sites {a : Site} {xs : List Site} {e : Site×Site} (h : e∈steps a xs) :
    e.1∈a::xs ∧ e.2∈a::xs := by
  induction xs generalizing a with
  | nil => contradiction
  | cons b xs ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · simp
    · obtain ⟨v,w⟩:=ih tail
      exact ⟨List.mem_cons_of_mem _ v,List.mem_cons_of_mem _ w⟩

/-- With no outstanding reservation, each actual charged junction has a
positive old site between the start of the subrow and its first endpoint. -/
theorem previous_witness {a : Site} {xs : List Site} {e : Site×Site}
    (ord : (a::xs).Pairwise byRank) (h : e∈badPairs false a xs) :
    ∃y∈a::xs,0<y.old ∧ a.rank≤y.rank ∧ y.rank≤e.1.rank := by
  induction xs generalizing a with
  | nil => contradiction
  | cons b xs ih =>
    have rest:= (List.pairwise_cons.mp ord).2
    have inTail : e∈badPairs (carry false a b) b xs := by simpa [badPairs,unpaid] using h
    by_cases up : rising a b=true
    · have eo:=lower_rank rest (step_sites (bad_is_inward inTail).1).1
      have pos : 0<a.old+b.old:=of_decide_eq_true ((Bool.and_eq_true_iff.mp up).2)
      have ab:=lower_rank ord (show b∈a::b::xs by simp)
      by_cases first : 0<a.old
      · exact ⟨a,by simp,first,Nat.le_refl _,Nat.le_trans ab eo⟩
      · exact ⟨b,by simp,by omega,ab,eo⟩
    · have state : carry false a b=false := by simp [carry,up]
      rw [state] at inTail
      obtain ⟨y,m,p,_,ey⟩:=ih rest inTail
      have full := List.mem_cons_of_mem a m
      exact ⟨y,full,p,lower_rank ord full,ey⟩

def separated (xs : List Site) (e f : Site×Site) :=
  ∃y∈xs,0<y.old ∧ e.2.rank≤y.rank ∧ y.rank≤f.1.rank

/-- Every two charged intervals are separated by the physical rank of a
positive old site. This is what permits charging distinct low-target gaps. -/
theorem separated_bad {a : Site} {xs : List Site} (pending : Bool)
    (ord : (a::xs).Pairwise byRank) :
    (badPairs pending a xs).Pairwise (separated (a::xs)) := by
  induction xs generalizing a pending with
  | nil => simp [badPairs]
  | cons b xs ih =>
    have tailOrder:=(List.pairwise_cons.mp ord).2
    have more := ih (carry pending a b) tailOrder
    have extend : ∀e f,separated (b::xs) e f→separated (a::b::xs) e f := by
      intro e f h
      obtain ⟨y,m,h⟩:=h
      exact ⟨y,List.mem_cons_of_mem _ m,h⟩
    have whole:=List.Pairwise.imp (fun {e f} h=>extend e f h) more
    by_cases bad : unpaid pending a b=true
    · have fl : falling a b=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp bad).1).2
      have clear : carry pending a b=false := by simp [carry,fl]
      simp only [badPairs,bad,ite_true,List.pairwise_cons]
      refine ⟨?_,whole⟩
      intro e he
      rw [clear] at he
      obtain ⟨y,m,h⟩:=previous_witness tailOrder he
      exact ⟨y,List.mem_cons_of_mem _ m,h⟩
    · simpa [badPairs,bad] using whole

end DequeSignedRows
