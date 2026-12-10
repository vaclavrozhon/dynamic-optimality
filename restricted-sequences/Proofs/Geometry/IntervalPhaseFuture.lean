import Geometry.PreorderTrace
import Mathlib.Data.List.Basic

/-! A one-sided reservoir of not-yet-served interval maxima. During a scan
all nonlast selected blocks acquire permanent weak suffix-maximality while
they remain in this reservoir. -/
namespace DequeSplit.IntervalPhases
open DequeHeights
noncomputable section
open Classical

def futureCredit : List Int → Nat
  | []=>0
  | x::xs=> (if ∃y∈xs,x<y then 1 else 0)+futureCredit xs

theorem future_stock (xs:List Int) : futureCredit xs≤xs.length :=by
  induction xs with
  | nil=>simp [futureCredit]
  | cons x xs ih=>simp only [futureCredit,List.length_cons];split <;> omega

theorem future_drop (x:Int) (xs:List Int) : futureCredit xs≤futureCredit (x::xs) := by
  simp only [futureCredit];omega

/-- One unit pays the last marked block. Every other marked block consumes
a distinct unit of the initial reservoir. This works for arbitrary cutoffs. -/
theorem future_scan (t b:Int) (xs:List Int) (fresh:Below t xs) :
    let after:=scanFrom t b xs
    after.count t+futureCredit after≤futureCredit xs+(if after.count t=0 then 0 else 1) := by
  induction xs generalizing b with
  | nil=>simp [scanFrom,futureCredit]
  | cons x xs ih=>
    have xt:=fresh x (by simp)
    have old:Below t xs:=fun y m=>fresh y (by simp [m])
    have no:xs.count t=0:=List.count_eq_zero.mpr (fun m=>by have:=old _ m;omega)
    have untouched {c:Int} (closed:¬∃y∈xs,c<y) : scanFrom t c xs=xs :=
      scanFrom_le t c xs (fun y m=>by by_contra hh;exact closed ⟨y,m,by omega⟩)
    by_cases bx:b<x
    · have smaller:¬∃v∈scanFrom t x xs,t<v := by
        rintro ⟨v,mem,high⟩;have:=scan_below t x xs old v mem;omega
      have pay:=ih x old
      simp only [scanFrom,ite_eq_left bx,List.count_cons_self,futureCredit,ite_eq_right smaller] at pay ⊢
      by_cases thick:∃y∈xs,x<y
      · simp only [ite_eq_left thick,Nat.add_one_ne_zero,ite_false] ; split at pay <;> omega
      · have idle:=untouched thick
        simp [ite_eq_right thick,idle,no]; omega
    · have pay:=ih b old
      have head:x≠t:=by omega
      simp only [scanFrom,ite_eq_right bx,List.count_cons_of_ne head,futureCredit] at pay ⊢
      by_cases thick:∃y∈xs,x<y
      · simp only [ite_eq_left thick];split <;> omega
      · have stuck:¬∃y∈xs,b<y:=by rintro ⟨y,ym,byy⟩; apply thick;exact ⟨y,ym,by omega⟩
        simp [untouched stuck,no,ite_eq_right thick]

/-- Interspersed near-end retirements consume no credit. -/
inductive FutureRun : List Int→List Int→Nat→Nat→Prop where
  | nil (xs:List Int) : FutureRun xs xs 0 0
  | probe {xs last t b scans cost} (fresh:Below t xs)
      (rest:FutureRun (scanFrom t b xs) last scans cost) :
      FutureRun xs last (scans+1) ((scanFrom t b xs).count t+cost)
  | drop {x xs last scans cost} (rest:FutureRun xs last scans cost) :
      FutureRun (x::xs) last scans cost

theorem FutureRun.bound {xs final scans cost} (run:FutureRun xs final scans cost) :
    cost+futureCredit final≤scans+futureCredit xs :=by
  induction run with
  | nil=>simp
  | @probe xs last t b scans cost fresh _ ih=>
    have row:=future_scan t b xs fresh
    dsimp only at row;split at row <;> omega
  | @drop x xs last scans cost _ ih=>have:=future_drop x xs;omega
end
end DequeSplit.IntervalPhases
#print axioms DequeSplit.IntervalPhases.FutureRun.bound
