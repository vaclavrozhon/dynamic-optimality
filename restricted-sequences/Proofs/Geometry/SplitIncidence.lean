import Geometry.SplitPreferred

/-! Absolute inorder ranks touched by each true Greedy split. Spans use
half-open endpoints and fixed rank coordinates for an entire execution. -/
namespace DequeSplit
open DequeHeights

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Span.holds (g : Span) (k : Nat) : Prop := g.lo≤k ∧ k<g.hi
instance (g : Span) (k : Nat) : Decidable (g.holds k) := inferInstanceAs (Decidable (_ ∧ _))

def marks (t : Int) (base : Nat) : List Int→List Nat
  | [] => []
  | x::xs => if x=t then base::marks t (base+1) xs else marks t (base+1) xs

def rowFee (g : Span) (row : List Nat) := (row.filter (fun k=>decide (g.holds k))).length

def rowHit (g : Span) (row : List Nat) := if rowFee g row=0 then 0 else 1

namespace Tree

def rows : Tree → List Int → Nat → List (List Nat)
  | .nil,_,_ => []
  | .node l s _ r,xs,base =>
    let x := (xs.drop l.size).headD 0
    let ls := (scanFrom s x (xs.take l.size).reverse).reverse
    let rs := scanFrom s x (xs.drop (l.size+1))
    marks s base (ls++s::rs) :: (l.rows ls base ++ r.rows rs (base+l.size+1))

def runFee (T : Tree) (xs : List Int) (base : Nat) (g : Span) := ((T.rows xs base).map (rowFee g)).sum

def runRows (T : Tree) (xs : List Int) (base : Nat) (g : Span) := ((T.rows xs base).map (rowHit g)).sum

def branchRanks : Tree → Nat → List Nat
  | .nil,_ => []
  | .node l _ _ r,b =>
    (if 0<l.size ∧ 0<r.size then [b+l.size] else []) ++
    l.branchRanks b ++ r.branchRanks (b+l.size+1)

theorem rows_split (l r : Tree) (s : Int) (dir : Bool) (L R : List Int) (x : Int) (b : Nat)
    (n : L.length=l.size) :
    (node l s dir r).rows (L++x::R) b =
      let ls := scanBack s x L
      let rs := scanFrom s x R
      marks s b (ls++s::rs) :: (l.rows ls b ++ r.rows rs (b+l.size+1)) := by
  simp [rows,scanBack,←n]

end Tree

theorem marks_append (t : Int) (b : Nat) (xs ys : List Int) :
    marks t b (xs++ys) = marks t b xs ++ marks t (b+xs.length) ys := by
  induction xs generalizing b with
  | nil => simp [marks]
  | cons x xs ih =>
    have e : b+1+xs.length=b+(xs.length+1) := by omega
    by_cases h : x=t <;> simp [marks,h,ih,e]

@[simp] theorem marks_length (t : Int) (b : Nat) (xs : List Int) : (marks t b xs).length=xs.count t := by
  induction xs generalizing b with
  | nil => simp [marks]
  | cons x xs ih => by_cases h : x=t <;> simp [marks,h,ih]

theorem marks_range (t : Int) (b : Nat) (xs : List Int) : ∀k∈marks t b xs,b≤k ∧ k<b+xs.length := by
  induction xs generalizing b with
  | nil => simp [marks]
  | cons x xs ih =>
    intro k m; by_cases h : x=t
    · simp only [marks,h,ite_true,List.mem_cons] at m
      rcases m with rfl|m; simp; have := ih _ k m; simp; omega
    · simp only [marks,h,ite_false] at m; have := ih _ k m; simp; omega

@[simp] theorem rowFee_append (g : Span) (a b : List Nat) : rowFee g (a++b)=rowFee g a+rowFee g b := by simp [rowFee]

theorem rowHit_le_one (g : Span) (r : List Nat) : rowHit g r≤1 := by unfold rowHit; split <;> decide

theorem rowHit_iff {g : Span} {r : List Nat} : rowHit g r=1 ↔ ∃k∈r,g.holds k := by
  simp [rowHit,rowFee,List.filter_eq_nil_iff]

theorem rowHit_append (g : Span) (a b : List Nat) : rowHit g (a++b)≤rowHit g a+rowHit g b := by
  simp only [rowHit,rowFee_append]; split <;> split <;> split <;> omega

theorem rows_volume (T : Tree) (xs : List Int) (base : Nat) :
    ((T.rows xs base).map List.length).sum=T.cost xs := by
  induction T generalizing xs base with
  | nil => rfl
  | node l s dir r ih jh => simp [Tree.rows,Tree.cost,marks_length,List.count_append,ih,jh]; omega

end DequeSplit
