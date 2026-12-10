import Geometry.UnderBoth
import Geometry.BlockVisibility

/-! A contiguous run with monotone exterior sides: probes enter only across
a still-present exterior, and a deletion removes an exposed endpoint. Once
an exterior side disappears it cannot return. Only productive probes count. -/
namespace DequeRunTariff
open DequeHeights DequeUnder

inductive Move where
  | peek (right : Bool) (cut : Int)
  | pop (right : Bool) (cut : Int)
  deriving Repr

def flip (right : Bool) (xs : List Int) := if right then xs.reverse else xs

@[simp] theorem flip_flip (b : Bool) (xs : List Int) : flip b (flip b xs)=xs := by cases b <;> simp [flip]
@[simp] theorem flip_size (b : Bool) (xs : List Int) : (flip b xs).length=xs.length := by cases b <;> simp [flip]

def Move.step (s : Int) (e : Move) (xs : List Int) : List Int :=
  match e with
  | .peek side cut => flip side (scanFrom s cut (flip side xs))
  | .pop side cut => DequeUnderBoth.step s side cut xs

def Move.fee (s : Int) (e : Move) (xs : List Int) : Nat :=
  match e with
  | .peek side cut => (scanFrom s cut (flip side xs)).count s
  | .pop side cut => DequeUnderBoth.price s side cut xs

def productive (n : Nat) := if n=0 then 0 else 1

private def selectedSide (l r side : Bool) := if side then r else l

def Allowed (l r : Bool) : Move→Prop
  | .peek side _ => selectedSide l r side=true
  | .pop side _ => selectedSide l r side=false

def whole (xs : List Int) (v q : Nat) : Prop :=
  ∃ p : DequeUnderBoth.Program, DequeUnderBoth.Legal xs p ∧ p.length≤xs.length ∧ p.length≤q ∧
    v≤DequeUnderBoth.cost xs p

def one (xs : List Int) (v q : Nat) : Prop :=
  ∃ p : DequeUnderAbs.Program, DequeUnderAbs.Legal xs p ∧ p.length≤q ∧
    v≤DequeUnderAbs.Cost xs p+2*DequeUnderBoth.coefficient*xs.length

def C : Nat := 4*(Arm.scanCoefficient+1)+2*DequeUnderBoth.coefficient+2

def summary (l r : Bool) (xs : List Int) (v q : Nat) : Prop :=
  match l,r with
  | true,true => v≤C*(xs.length+q)+DequeBlocks.potential xs
  | false,true => one xs v q
  | true,false => one xs.reverse v q
  | false,false => whole xs v q

private theorem whole_bound {xs v q} (h : whole xs v q) : v≤2*DequeUnderBoth.coefficient*xs.length := by
  obtain ⟨p,legal,n,_,fee⟩ := h
  have up := DequeUnderBoth.prefix_linear xs p legal n
  have size := Nat.mul_le_mul_left DequeUnderBoth.coefficient (show xs.length+p.length≤xs.length+xs.length by omega)
  have target : 2*DequeUnderBoth.coefficient*xs.length=DequeUnderBoth.coefficient*(xs.length+xs.length) := by
    rw [Nat.mul_add,Nat.mul_comm 2 _,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
  rw [target]
  exact Nat.le_trans fee (Nat.le_trans up size)

private theorem unit_le : 2≤C := by unfold C; omega

private theorem one_bound {xs v q} (h : one xs v q) : v≤C*(xs.length+q) := by
  obtain ⟨p,legal,n,fee⟩ := h
  have up := DequeUnderAbs.arbitrary_cost xs p legal
  have size := Nat.mul_le_mul_left (Arm.scanCoefficient+1) n
  have n1 := Nat.mul_le_mul_left (xs.length+q) (show 2*DequeUnderBoth.coefficient≤C by unfold C; omega)
  have tight : (Arm.scanCoefficient+1)*(4*xs.length)+2*DequeUnderBoth.coefficient*xs.length≤C*xs.length := by
    rw [←Nat.mul_assoc,Nat.mul_comm (Arm.scanCoefficient+1) 4,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold C; omega)
  have per := Nat.mul_le_mul_right q (show Arm.scanCoefficient+1≤C by dsimp [C]; omega)
  rw [Nat.mul_add] at up ⊢
  omega

theorem budget {l r xs v q} (h : summary l r xs v q) :
    v≤(C+2)*(xs.length+q) := by
  have reserve := DequeBlocks.potential_le xs
  have expand : (C+2)*(xs.length+q)=C*(xs.length+q)+2*xs.length+2*q := by simp only [Nat.add_mul,Nat.mul_add]; omega
  rw [expand]
  cases l <;> cases r
  · have z := whole_bound h
    have cmp := Nat.mul_le_mul_right xs.length (show 2*DequeUnderBoth.coefficient≤C by unfold C; omega)
    rw [Nat.mul_add]; omega
  · have := one_bound h; omega
  · have v' := one_bound h
    simp only [List.length_reverse] at v'; omega
  · change v≤C*(xs.length+q)+DequeBlocks.potential xs at h
    omega

theorem empty (l r : Bool) (xs : List Int) : summary l r xs 0 0 := by
  cases l <;> cases r
  · exact ⟨[],trivial,Nat.zero_le _,by simp,Nat.le_refl _⟩
  · exact ⟨[],trivial,by simp,Nat.zero_le _⟩
  · exact ⟨[],trivial,by simp,Nat.zero_le _⟩
  · exact Nat.zero_le _

private theorem from_whole {xs v q} (h : whole xs v q) (rev : Bool) :
    one (flip rev xs) v q := by
  exact ⟨[],trivial,Nat.zero_le _, by simpa [DequeUnderAbs.Cost] using whole_bound h⟩

theorem relax {l r l' r' xs v q} (left : l'=true→l=true) (right : r'=true→r=true)
    (h : summary l' r' xs v q) : summary l r xs v q := by
  cases l <;> cases r <;> cases l' <;> cases r' <;> simp at left right <;>
    first | exact h | exact from_whole h false | exact from_whole h true | skip
  · change _≤_
    have z := one_bound (from_whole h false)
    simp only [flip_size] at z; omega
  · change _≤_
    have z := one_bound (xs:=xs) h
    omega
  · change _≤_
    have z := one_bound (xs:=xs.reverse) h
    simp only [List.length_reverse] at z
    omega

private theorem fresh' {s : Int} {xs : List Int} (f : ∀v∈xs,v<s) : DequeEquiv.Fresh s xs := by
  intro i hi
  simpa [DequeEquiv.atHeight,List.getElem?_eq_getElem hi] using f _ (List.getElem_mem hi)

private theorem zero_scan {s b : Int} {xs : List Int} (zero : (scanFrom s b xs).count s=0) :
    scanFrom s b xs=xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    by_cases hit : b<x
    · simp [scanFrom,hit] at zero
    · simp only [scanFrom,ite_eq_right hit,List.count_cons] at zero ⊢
      exact congrArg (List.cons x) (ih (by omega))

private theorem one_cons {xs v q : _} {s : Int} (c : Command) (f : ∀w∈xs,w<s)
    (nz : ∀k,c=.near k→xs≠[]) (noPush : c≠.push)
    (shrinks : (DequeUnderAbs.step s c xs).length≤xs.length)
    (_paid : DequeUnderAbs.price s c xs>0)
    (tail : one (DequeUnderAbs.step s c xs) v q) :
    one xs (DequeUnderAbs.price s c xs+v) (1+q) := by
  obtain ⟨p,legal,len,fee⟩ := tail
  have dd := Nat.mul_le_mul_left (2*DequeUnderBoth.coefficient) shrinks
  exact ⟨(s,c)::p,⟨fresh' f,nz,noPush,legal⟩,by simp;omega,by simp [DequeUnderAbs.Cost];omega⟩

private theorem pop_one {xs : List Int} {s k : Int} {v q}
    (f : ∀w∈xs,w<s) (nz : xs≠[]) (tail : one (DequeUnderAbs.step s (.near k) xs) v q) :
    one xs (DequeUnderAbs.price s (.near k) xs+v) (1+q) := by
  apply one_cons _ f (fun _ _=>nz) (by simp) _ _ tail
  · simp [DequeUnderAbs.step]
  · simp [DequeUnderAbs.price]; omega

private theorem peek_one {xs : List Int} {s k : Int} {v q}
    (f : ∀w∈xs,w<s) (tail : one (DequeUnderAbs.step s (.far k) xs) v q) :
    one xs (DequeUnderAbs.price s (.far k) xs+v) (productive (DequeUnderAbs.price s (.far k) xs)+q) := by
  by_cases zero : (scanFrom s k xs.reverse).count s=0
  · have unchanged := zero_scan zero
    simpa [DequeUnderAbs.step,DequeUnderAbs.price,unchanged,show xs.reverse.count s=0 by simpa [unchanged] using zero,productive] using tail
  · have nz : productive (DequeUnderAbs.price s (.far k) xs)=1 := by simp [productive,DequeUnderAbs.price,zero]
    rw [nz]
    apply one_cons (.far k) f (by simp) (by simp) _ _ tail
    · simp [DequeUnderAbs.step]
    · change 0<(scanFrom s k xs.reverse).count s; omega

private theorem double_peek (right : Bool) {s k : Int} {xs : List Int} {v q : Nat}
    (fresh : ∀w∈xs,w<s) (tail : summary true true ((Move.peek right k).step s xs) v q) :
    summary true true xs ((Move.peek right k).fee s xs+v) (productive ((Move.peek right k).fee s xs)+q) := by
  let ys := flip right xs
  let zs := scanFrom s k ys
  have hf : ∀w∈ys,w<s := by cases right <;> simpa [ys,flip] using fresh
  have fee := DequeBlocks.scan_pay s k ys hf
  have p1 : DequeBlocks.potential ys=DequeBlocks.potential xs := by cases right <;> simp [ys,flip]
  have p2 : DequeBlocks.potential (flip right zs)=DequeBlocks.potential zs := by cases right <;> simp [flip]
  have dz : (flip right zs).length=xs.length := by simp [zs,ys]
  change v≤C*((flip right zs).length+q)+DequeBlocks.potential (flip right zs) at tail
  rw [p2,dz] at tail
  rw [p1] at fee
  change zs.count s+DequeBlocks.potential zs≤DequeBlocks.potential xs+2*productive (zs.count s) at fee
  change zs.count s+v≤C*(xs.length+(productive (zs.count s)+q))+DequeBlocks.potential xs
  have extra := Nat.mul_le_mul_right (productive (zs.count s)) unit_le
  simp only [Nat.mul_add] at tail ⊢
  omega

theorem cons {l r : Bool} {xs : List Int} {s : Int} {e : Move} {v q : Nat}
    (allowed : Allowed l r e) (fresh : ∀w∈xs,w<s) (nz : xs≠[])
    (tail : summary l r (e.step s xs) v q) :
    summary l r xs (e.fee s xs+v) (productive (e.fee s xs)+q) := by
  have flipFresh : ∀w∈xs.reverse,w<s := by simpa using fresh
  cases e with
  | peek side cut =>
    cases l <;> cases r <;> cases side <;> simp [Allowed,selectedSide] at allowed
    · exact peek_one fresh tail
    · simpa [summary,Move.fee,Move.step,flip,DequeUnderAbs.step,DequeUnderAbs.price] using
        (peek_one (s:=s) (k:=cut) flipFresh (by simpa [summary,Move.step,flip,DequeUnderAbs.step] using tail))
    · exact double_peek false fresh tail
    · exact double_peek true fresh tail
  | pop side cut =>
    cases l <;> cases r <;> cases side <;> simp [Allowed,selectedSide] at allowed
    · exact ⟨(s,false,cut)::tail.choose,⟨fresh' fresh,nz,tail.choose_spec.1⟩,by
        have h := tail.choose_spec.2.1
        have pos := List.length_pos_iff.mpr nz
        simp [Move.step,DequeUnderBoth.step,DequeUnderAbs.step] at h ⊢;omega,by
        have h := tail.choose_spec.2.2.1
        simp [Move.fee,DequeUnderBoth.price,DequeUnderAbs.price,productive];omega,by
        have h := tail.choose_spec.2.2.2
        exact Nat.add_le_add_left h _⟩
    · exact ⟨(s,true,cut)::tail.choose,⟨fresh' fresh,nz,tail.choose_spec.1⟩,by
        have h := tail.choose_spec.2.1
        have pos := List.length_pos_iff.mpr nz
        simp [Move.step,DequeUnderBoth.step,DequeUnderAbs.step] at h ⊢;omega,by
        have h := tail.choose_spec.2.2.1
        simp [Move.fee,DequeUnderBoth.price,DequeUnderAbs.price,productive];omega,by
        have h := tail.choose_spec.2.2.2
        exact Nat.add_le_add_left h _⟩
    · simpa [summary,Move.fee,Move.step,flip,DequeUnderBoth.price,DequeUnderBoth.step,DequeUnderAbs.price,productive] using
        (pop_one (s:=s) (k:=cut) fresh nz tail)
    · simpa [summary,Move.fee,Move.step,flip,DequeUnderBoth.price,DequeUnderBoth.step,DequeUnderAbs.price,productive] using
        (pop_one (s:=s) (k:=cut) flipFresh (by simpa using nz) (by simpa [summary,Move.step,DequeUnderBoth.step] using tail))

end DequeRunTariff
