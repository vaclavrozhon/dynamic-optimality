import Geometry.SplitIncidence
import Geometry.PreorderTrace

/-! A prescribed signed entry ceiling on each ray of every split. The old
source height remains a second ceiling. Source ranks are global inorder
ranks and the returned rows list actual selected ranks, including the pivot. -/
namespace DequeSplit
open DequeHeights

structure Ceilings where
  left : Nat→Int
  right : Nat→Int

namespace Tree

def genRows : Tree → Ceilings → List Int → Nat → List (List Nat)
  | .nil,_,_,_ => []
  | .node l s _ r,C,xs,b =>
    let p := b+l.size
    let x := (xs.drop l.size).headD 0
    let ls := scanBack s (min (C.left p) x) (xs.take l.size)
    let rs := scanFrom s (min (C.right p) x) (xs.drop (l.size+1))
    marks s b (ls++s::rs)::(l.genRows C ls b++r.genRows C rs (p+1))

def genCost (T : Tree) (C : Ceilings) (xs : List Int) (b : Nat) :=
  ((T.genRows C xs b).map List.length).sum

theorem genRows_split (l r : Tree) (s : Int) (d : Bool) (C : Ceilings) (L R : List Int) (x : Int) (b : Nat)
    (size : L.length=l.size) :
    (node l s d r).genRows C (L++x::R) b =
    let p := b+l.size
    let ls := scanBack s (min (C.left p) x) L
    let rs := scanFrom s (min (C.right p) x) R
    marks s b (ls++s::rs)::(l.genRows C ls b++r.genRows C rs (p+1)) := by
  simp [genRows,←size]

@[simp] theorem genRows_length (T : Tree) (C : Ceilings) (xs : List Int) (b : Nat) :
    (T.genRows C xs b).length=T.size := by
  induction T generalizing xs b with
  | nil => rfl
  | node l s d r ih jh => simp [genRows,size,ih,jh]; omega

theorem genCost_split (l r : Tree) (s : Int) (d : Bool) (C : Ceilings) (L R : List Int) (x : Int) (b : Nat)
    (size : L.length=l.size) :
    (node l s d r).genCost C (L++x::R) b =
    let p := b+l.size
    let ls := scanBack s (min (C.left p) x) L
    let rs := scanFrom s (min (C.right p) x) R
    1+ls.count s+rs.count s+l.genCost C ls b+r.genCost C rs (p+1) := by
  simp [genCost,genRows_split l r s d C L R x b size]; omega

end Tree
end DequeSplit
