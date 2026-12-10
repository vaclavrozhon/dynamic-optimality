import Audits.OscillatorFamily

/-! An ordered pattern with freely chosen rows inside each side group
and freely chosen rows for each distinct column of its middle group. -/
namespace DequeSoft
open DequeMatrix DequeOscMatrix

structure Witness (k b : Nat) {α : Type} (row col : α→Nat) where
  guard : α
  center : α
  p : Fin k→α
  q : Fin k→α
  mid : Fin b→α
  guardRow : row guard<row center
  leftRows : ∀i,row guard<row (p i) ∧ row (p i)<row center
  middleRows : ∀i,row center<row (mid i)
  rightRows : ∀i j,row (mid j)<row (q i)
  middleCols : ∀i,col center<col (mid i) ∧ col (mid i)<col guard
  middleOrder : ∀i j,i<j→col (mid i)<col (mid j)
  arms : ∀i,col (p i)<col (q i) ∧ col (q i)<col center
  order : ∀i j,i<j→col (q i)<col (p j)

def Avoids (k b : Nat) (m : Matrix) (r c : Nat) : Prop :=
  Witness k b (fun z : Mark m r c=>z.row) (fun z=>z.col) → False

def Witness.map {k b : Nat} {α β : Type} {r c : α→Nat} {r' c' : β→Nat}
    (W : Witness k b r c) (f : α→β)
    (rows : ∀x y,r x<r y→r' (f x)<r' (f y))
    (cols : ∀x y,c x<c y→c' (f x)<c' (f y)) : Witness k b r' c' where
  guard:=f W.guard
  center:=f W.center
  p:=fun i=>f (W.p i)
  q:=fun i=>f (W.q i)
  mid:=fun i=>f (W.mid i)
  guardRow:=rows _ _ W.guardRow
  leftRows i:=⟨rows _ _ (W.leftRows i).1,rows _ _ (W.leftRows i).2⟩
  middleRows i:=rows _ _ (W.middleRows i)
  rightRows i j:=rows _ _ (W.rightRows i j)
  middleCols i:=⟨cols _ _ (W.middleCols i).1,cols _ _ (W.middleCols i).2⟩
  middleOrder i j lt:=cols _ _ (W.middleOrder i j lt)
  arms i:=⟨cols _ _ (W.arms i).1,cols _ _ (W.arms i).2⟩
  order i j lt:=cols _ _ (W.order i j lt)

end DequeSoft

namespace DequeSoft
open DequeMatrix DequeOscMatrix

theorem reflects {k b r c s t} {m a : Matrix} (h : Avoids k b m r c)
    (f : Mark a s t→Mark m r c)
    (rows : ∀x y,x.row<y.row→(f x).row<(f y).row)
    (cols : ∀x y,x.col<y.col→(f x).col<(f y).col) :
    Avoids k b a s t := fun W=>h (W.map f rows cols)

theorem diagonal_avoids {k b r c t} {m : Matrix} (bp : 0<b) (h : Avoids k b m r c) :
    Avoids k b (diagonal m r c) (t*r) (t*c) := by
  intro W
  let M := Mark (diagonal m r c) (t*r) (t*c)
  have hr : 0<r := by have := W.guard.rowBound;by_cases z : r=0 <;> simp_all <;> omega
  have hc : 0<c := by have := W.guard.colBound;by_cases z : c=0 <;> simp_all <;> omega
  have equal (z : M) : z.row/r=z.col/c := of_decide_eq_true (Bool.and_eq_true_iff.mp z.hit).1
  let Block (z : M) := z.row/r=W.guard.row/r
  have inside (z : M) (early : W.guard.row≤z.row) (left : z.col≤W.guard.col) : Block z := by
    have x := Nat.div_le_div_right (c:=r) early
    have y := Nat.div_le_div_right (c:=c) left
    rw [←equal z,←equal W.guard] at y
    exact Nat.le_antisymm y x
  let zero : Fin b := ⟨0,bp⟩
  have mc := W.middleCols zero
  have gr := W.guardRow
  let G : Witness k b (fun z : Subtype Block=>z.val.row) (fun z=>z.val.col) := {
    guard:=⟨W.guard,rfl⟩
    center:=⟨W.center,inside _ (by omega) (by omega)⟩
    p:=fun i=>⟨W.p i,inside _ (Nat.le_of_lt (W.leftRows i).1) (by have := W.arms i; omega)⟩
    q:=fun i=>⟨W.q i,inside _ (by have := W.middleRows zero;have := W.rightRows i zero;omega)
      (by have := W.arms i;omega)⟩
    mid:=fun i=>⟨W.mid i,inside _ (by have := W.middleRows i;omega) (Nat.le_of_lt (W.middleCols i).2)⟩
    guardRow:=W.guardRow
    leftRows:=W.leftRows
    middleRows:=W.middleRows
    rightRows:=W.rightRows
    middleCols:=W.middleCols
    middleOrder:=W.middleOrder
    arms:=W.arms
    order:=W.order }
  let f : Subtype Block→Mark m r c := fun z=>
    ⟨z.val.row%r,z.val.col%c,Nat.mod_lt _ hr,Nat.mod_lt _ hc,(Bool.and_eq_true_iff.mp z.val.hit).2⟩
  apply h (G.map f _ _)
  · intro x y lt
    have same : x.val.row/r=y.val.row/r := x.property.trans y.property.symm
    have a := Nat.div_add_mod x.val.row r
    have d := Nat.div_add_mod y.val.row r
    rw [same] at a
    change x.val.row%r<y.val.row%r
    omega
  · intro x y lt
    have same : x.val.row/r=y.val.row/r := x.property.trans y.property.symm
    rw [equal x.val,equal y.val] at same
    have a := Nat.div_add_mod x.val.col c
    have d := Nat.div_add_mod y.val.col c
    rw [same] at a
    change x.val.col%c<y.val.col%c
    omega

end DequeSoft
