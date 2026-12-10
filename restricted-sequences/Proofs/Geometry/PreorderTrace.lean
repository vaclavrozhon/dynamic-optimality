import Geometry.SplitStrahler
import Geometry.PathHistory

/-! Literal chronological execution of ordinary geometric Greedy on BST
preorder ranks. Interval recursion keeps all previously searched columns
in the actual dictionary. -/
namespace DequeSplit
open DequeHeights DequePathSearch

namespace Tree

def label : Tree → Int → Tree
  | .nil,_ => .nil
  | .node l _ d r,t => .node (l.label (t+1)) t d (r.label (t+1+l.size))

@[simp] theorem label_size (T : Tree) (t : Int) : (T.label t).size=T.size := by
  induction T generalizing t with
  | nil => rfl
  | node l s d r ih jh => simp [label,size,ih,jh]

@[simp] theorem label_rank (T : Tree) (t : Int) : (T.label t).strahler=T.strahler := by
  induction T generalizing t with
  | nil => rfl
  | node l s d r ih jh => simp [label,strahler,ih,jh]

@[simp] theorem label_lightMass (T : Tree) (t : Int) : (T.label t).lightMass=T.lightMass := by
  induction T generalizing t with
  | nil => rfl
  | node l s d r ih jh => simp [label,lightMass,ih,jh]

theorem label_lower (T : Tree) (t : Int) : ∀v∈(T.label t).times,t≤v := by
  induction T generalizing t with
  | nil => simp [label,times]
  | node l s d r ih jh =>
    intro v m; simp only [label,times,List.mem_cons,List.mem_append] at m
    rcases m with rfl|hl|hr; omega; have := ih _ v hl; omega; have := jh _ v hr; omega

@[simp] theorem label_ordered (T : Tree) (t : Int) : (T.label t).ordered := by
  induction T generalizing t with
  | nil => trivial
  | node l s d r ih jh =>
    refine ⟨?_,ih _,jh _⟩
    intro v m; rcases List.mem_append.mp m with m|m
    · have := l.label_lower _ v m; omega
    · have := r.label_lower _ v m; omega

theorem label_fresh (T : Tree) (t : Int) (xs : List Int) (fresh : ∀v∈xs,v<t) :
    (T.label t).Fresh xs := by
  intro s m v mv; have := T.label_lower t s m; have := fresh v mv; omega

/-- Ordinary search ranks in root/left/right order. The ranks are measured
in the fixed global dictionary, offset by the size of the prefix. -/
def preorder : Tree → Nat → List Nat
  | .nil,_ => []
  | .node l _ _ r,b => (b+l.size) :: (l.preorder b ++ r.preorder (b+l.size+1))

@[simp] theorem preorder_length (T : Tree) (b : Nat) : (T.preorder b).length=T.size := by
  induction T generalizing b with
  | nil => rfl
  | node l s d r ih jh => simp [preorder,size,ih,jh]; omega

theorem preorder_range (T : Tree) (b : Nat) : ∀i∈T.preorder b,b≤i ∧ i<b+T.size := by
  induction T generalizing b with
  | nil => simp [preorder]
  | node l s d r ih jh =>
    intro i mem; simp only [preorder,List.mem_cons,List.mem_append] at mem
    simp only [size]
    rcases mem with rfl|m|m
    · omega
    · have := ih _ i m; omega
    · have := jh _ i m; omega

end Tree

def advance (t : Int) (xs : List Int) : List Nat→List Int
  | [] => xs
  | i::is => advance (t+1) (searchAt t xs i) is

theorem advance_append (t : Int) (xs : List Int) (a b : List Nat) :
    advance t xs (a++b)=advance (t+a.length) (advance t xs a) b := by
  induction a generalizing t xs with
  | nil => simp [advance]
  | cons i a ih =>
    simp only [List.cons_append,advance,ih,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int]
    congr 1; omega

theorem price_append (t : Int) (xs : List Int) (a b : List Nat) :
    searchCost t xs (a++b) = searchCost t xs a + searchCost (t+a.length) (advance t xs a) b := by
  induction a generalizing t xs with
  | nil => simp [advance,searchCost]
  | cons i a ih =>
    simp only [List.cons_append,searchCost,advance,ih,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,Nat.add_assoc]
    rw [show t+1+(a.length:Int)=t+(a.length+1) by omega]

/-- Only the closest right guard can change while the traversal remains
on the left of a settled upper boundary. -/
inductive SameTail : List Int → List Int → Prop where
  | empty : SameTail [] []
  | guarded (x y : Int) (xs : List Int) : SameTail (x::xs) (y::xs)

theorem SameTail.refl (xs : List Int) : SameTail xs xs := by cases xs with | nil => exact .empty | cons x xs => exact .guarded x x xs

theorem SameTail.trans {a b c} (h : SameTail a b) (k : SameTail b c) : SameTail a c := by
  cases h with
  | empty => exact k
  | guarded x y tail => cases k; constructor

abbrev Below (s : Int) (xs : List Int) := ∀v∈xs,v<s

theorem scan_below (s b : Int) (xs : List Int) (fresh : Below s xs) : Below (s+1) (scanFrom s b xs) := by
  intro v m; rcases scan_mem s b xs m with rfl|old; omega; have := fresh v old; omega

theorem back_below (s b : Int) (xs : List Int) (fresh : Below s xs) : Below (s+1) (scanBack s b xs) := by
  intro v m; have old := scan_below s b xs.reverse (by simpa [Below] using fresh)
  exact old v (List.mem_reverse.mp m)

theorem scan_guard (s b : Int) (R : List Int) (old : Below s R) (guard : Guarded R) :
    SameTail R (scanFrom s b R) ∧ Guarded (scanFrom s b R) ∧ (scanFrom s b R).count s≤1 := by
  cases R with
  | nil => simp [scanFrom,Guarded,SameTail.empty]
  | cons x xs =>
    have tail : ∀v∈xs,v≤x := guard
    have low : ∀v∈xs,v<s := fun v m=>old v (by simp [m])
    have xslt := old x (by simp)
    have n : s∉xs := by intro m; have := low s m; omega
    by_cases yes : b<x
    · simp [scanFrom,yes,scanFrom_le s x xs tail,SameTail.guarded,Guarded,List.count_eq_zero.mpr n]
      exact fun v mv=>Int.le_of_lt (low v mv)
    · have clamp : ∀v∈xs,v≤b := by intro v m; have := tail v m; omega
      simp [scanFrom,yes,scanFrom_le s b xs clamp,SameTail.guarded,Guarded,List.count_eq_zero.mpr n,show x≠s by omega]
      exact tail

end DequeSplit
