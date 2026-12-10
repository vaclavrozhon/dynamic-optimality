import Geometry.TraversalInward
import Geometry.TraversalActivityGrowth

/-! A physical nonterminal inward junction can be paid by a unique
nongrowing successor cell. At any height threshold where its two targets
are high both successor weights pay one unit. -/
namespace DequeTraversal.Trace
open DequeGrid
open DequeGrid.Grid (logHeight)
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

structure InwardPair where
  old : Nat
  left : Nat
  right : Nat
  next : Nat
  adjacent : A.Adjacent old left right
  leftNext : A.Previous old next left
  rightNext : A.Previous old next right
  toRight : left<A.src next
  toLeft : A.src next<right

namespace InwardPair
variable {A}

def ofArrivals {s t v x y : Nat} (a : A.Adjacent s x y)
    (l : A.Previous s t x) (r : A.Previous s v y) (d : x<A.src t) (f : A.src v<y) :
    A.InwardPair := by
  have eq:=A.inward_same_date a l r d f
  subst v
  exact ⟨s,x,y,t,a,l,r,d,f⟩

def key (e : A.InwardPair) := (e.old,e.left,e.right)

def useRight (e : A.InwardPair) (h : Nat→Nat) : Bool := decide (h e.right<h e.left)
def receipt (e : A.InwardPair) (d : Bool) := (e.next,if d then e.right else e.left)
def charge (e : A.InwardPair) (h : Nat→Nat) := e.receipt (e.useRight h)

theorem ray (e : A.InwardPair) (d : Bool) :
    A.RayHit d (e.receipt d).1 (e.receipt d).2 := by
  cases d with
  | true => exact ⟨e.rightNext.2.1,by simpa [receipt,rayRank] using e.toLeft⟩
  | false => exact ⟨e.leftNext.2.1,by simpa [receipt,rayRank] using e.toRight⟩

theorem reciprocal (e : A.InwardPair) (d : Bool) :
    A.sponsor d (e.receipt d).1 (e.receipt d).2=(e.receipt (!d)).2 := by
  cases d with
  | true =>
    exact A.sponsor_delivers_right e.adjacent e.rightNext.2.2.1 e.rightNext.2.2.2 e.rightNext.2.1 e.toLeft
  | false =>
    exact A.sponsor_delivers_left e.adjacent e.leftNext.2.2.1 e.leftNext.2.2.2 e.leftNext.2.1 e.toRight

theorem charge_nongrowing (e : A.InwardPair) (h : Nat→Nat) :
    h (e.charge h).2≤h (A.sponsor (e.useRight h) (e.charge h).1 (e.charge h).2) := by
  unfold charge;rw [e.reciprocal]
  by_cases low : h e.right<h e.left <;> simp [useRight,receipt,low] <;> omega

theorem receipt_unique (e f : A.InwardPair) (d : Bool)
    (same : e.receipt d=f.receipt d) : e.key=f.key := by
  have time : e.next=f.next:=congrArg Prod.fst same
  have sameSponsor:=congrArg (fun p : Nat×Nat=>A.sponsor d p.1 p.2) same
  rw [e.reciprocal,f.reciprocal] at sameSponsor
  have k:=congrArg Prod.snd same
  cases d with
  | false =>
    have l : e.left=f.left:=k
    have r : e.right=f.right:=sameSponsor
    have pre:=e.leftNext
    rw [time,l] at pre
    exact Prod.ext (A.previous_unique pre f.leftNext) (Prod.ext l r)
  | true =>
    have l : e.left=f.left:=sameSponsor
    have r : e.right=f.right:=k
    have pre:=e.rightNext
    rw [time,r] at pre
    exact Prod.ext (A.previous_unique pre f.rightNext) (Prod.ext l r)

theorem charge_unique (e f : A.InwardPair) (h : Nat→Nat)
    (same : e.charge h=f.charge h) : e.key=f.key := by
  have side : e.useRight h=f.useRight h := by
    by_cases eq : e.useRight h=f.useRight h
    · exact eq
    · have a:=e.ray (e.useRight h);have b:=f.ray (f.useRight h)
      change A.RayHit (e.useRight h) (e.charge h).1 (e.charge h).2 at a
      rw [same] at a
      have a1:=a.2
      have b1:=b.2
      change rayRank (f.useRight h) (A.src (f.charge h).1)<rayRank (f.useRight h) (f.charge h).2 at b1
      cases h1:e.useRight h <;> cases h2:f.useRight h <;> simp [h1,h2,rayRank] at eq a1 b1 <;> omega
  apply e.receipt_unique f (e.useRight h)
  unfold charge at same;rw [←side] at same;exact same

theorem both_high (e : A.InwardPair) (h : Nat→Nat) (j : Nat)
    (left : j≤h e.left) (right : j≤h e.right) (d : Bool) :
    j≤min (h (A.sponsor d (e.receipt d).1 (e.receipt d).2)) (h (e.receipt d).2) := by
  rw [e.reciprocal];cases d <;> simp [receipt] <;> omega

/-- Every selected pair has distinct payment even if individual old
rows include an arbitrary collection of junctions. -/
theorem bill_nodup (E : List A.InwardPair) (unique : (E.map key).Nodup) (h : Nat→Nat) :
    (E.map (fun e=>e.charge h)).Nodup :=
  List.pairwise_map.mpr ((List.pairwise_map.mp unique).imp
    (fun neq eq=>neq (charge_unique _ _ h eq)))

private theorem count_modes {α : Type} (xs : List α) (f : α→Bool) :
    xs.length=(xs.filter (fun e=>decide (f e=false))).length+
      (xs.filter (fun e=>decide (f e=true))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases test:f x <;> simp [test] at ih ⊢ <;> omega

theorem actual_bill (E : List A.InwardPair) (unique : (E.map key).Nodup) :
    E.length≤2*(growthConstant*(2*n+3*total (List.range n) A.growthWeight)) := by
  let h:=logHeight A.growthWeight
  let paid (d : Bool):=E.filter (fun e=>decide (e.useRight h=d))
  have slice (d : Bool) : (paid d).length≤growthConstant*(2*n+3*total (List.range n) A.growthWeight) := by
    let L:=(paid d).map (fun e=>e.charge h)
    have inj : L.Nodup := bill_nodup _ (List.pairwise_map.mpr
      ((List.pairwise_map.mp unique).filter _)) h
    have locate (p) (hp : p∈L) : ∃e∈E,e.useRight h=d ∧ e.charge h=p := by
      obtain ⟨e,em,ep⟩:=List.mem_map.mp hp
      obtain ⟨ee,side⟩:=List.mem_filter.mp em
      exact ⟨e,ee,of_decide_eq_true side,ep⟩
    apply Nat.le_trans (by simp [L] : (paid d).length≤L.length)
    apply A.all_nongrowing (d:=d) L inj
    · intro p hp
      obtain ⟨e,_,side,rfl⟩:=locate _ hp
      rw [←side];exact e.ray (e.useRight h)
    · intro p hp
      obtain ⟨e,_,side,rfl⟩:=locate _ hp
      have co:=e.charge_nongrowing h
      rw [side] at co
      exact co
  have len : E.length=(paid false).length+(paid true).length:=count_modes E (fun e=>e.useRight h)
  have a:=slice false;have b:=slice true;omega

end InwardPair
end
end DequeTraversal.Trace
