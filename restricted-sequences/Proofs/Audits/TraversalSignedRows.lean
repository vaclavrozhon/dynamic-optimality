import Std

/-! The signed sum on a whole directional ray.  Each selected site points
toward the true source of its next contact, or to an arbitrary side if final.
The two virtual end sites have zero weight and point away from the ray. -/
namespace DequeSignedRows

structure Site where
  rank : Nat
  rightward : Bool
  old : Nat
  later : Nat
deriving Repr, DecidableEq

def leftEnd : Site := ⟨0,false,0,0⟩
def rightEnd : Site := ⟨0,true,0,0⟩

def edges (start stop : Site) : List Site → List (Site×Site)
  | [] => [(start,stop)]
  | x::xs => (start,x)::edges x stop xs

def total {α : Type} (xs : List α) (f : α→Int) : Int := (xs.map f).sum

theorem sum_add {α : Type} (xs : List α) (f g : α→Int) :
    total xs (fun x=>f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

theorem sum_sub {α : Type} (xs : List α) (f g : α→Int) :
    total xs (fun x=>f x-g x)=total xs f-total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

theorem flow_sum (start stop : Site) (xs : List Site) (a b : Site→Int) :
    total (edges start stop xs) (fun e=>a e.1 + b e.2) =
      a start + total xs (fun x=>a x+b x) + b stop := by
  induction xs generalizing start with
  | nil => simp [edges,total]
  | cons x xs ih =>
    have tail:=ih x
    simp only [total,edges,List.map_cons,List.sum_cons] at *
    omega

def outflow (s : Site) : Int := if s.rightward then s.later else -(s.old:Int)
def inflow (s : Site) : Int := if s.rightward then -(s.old:Int) else s.later

/-- Scores directed along this edge, after removing the two scores at every
mutually chosen edge. Each real site's unremoved score is on its chosen edge. -/
def residual : Site×Site→Int
  | (x,y) => match x.rightward,y.rightward with
    | true,true => (x.later:Int)-y.old
    | false,false => (y.later:Int)-x.old
    | _,_ => 0

def outward : Site×Site→Int
  | (x,y) => if !x.rightward && y.rightward then (x.old:Int)+y.old else 0

def inward : Site×Site→Int
  | (x,y) => if x.rightward && !y.rightward then (x.later:Int)+y.later else 0

private theorem edge_balance (e : Site×Site) :
    residual e = (outflow e.1 + inflow e.2)+outward e-inward e := by
  rcases e with ⟨⟨i,b,o,s⟩,⟨j,c,p,t⟩⟩
  cases b <;> cases c <;> simp [residual,outflow,inflow,outward,inward] <;> omega

private theorem vertex_balance (x : Site) : outflow x+inflow x=(x.later:Int)-x.old := by
  cases x with
  | mk i b o s => cases b <;> simp [outflow,inflow] <;> omega

/-- On any physical ray, its residual scores are the net column change of
weight plus outward old indicators minus reciprocal inward successor
indicators. The two end fees are already in the outward sum. -/
theorem row_balance (xs : List Site) :
    total (edges leftEnd rightEnd xs) residual =
      (total xs (fun x=>(x.later:Int))-total xs (fun x=>(x.old:Int)))+
      total (edges leftEnd rightEnd xs) outward-total (edges leftEnd rightEnd xs) inward := by
  have algebra : residual = fun e=>(outflow e.1+inflow e.2)+outward e-inward e :=
    funext edge_balance
  have vert : (fun x=>outflow x+inflow x)=(fun x=>(x.later:Int)-x.old) :=
    funext vertex_balance
  rw [algebra,sum_sub,sum_add,flow_sum,vert,sum_sub]
  simp [outflow,inflow,leftEnd,rightEnd]

/-- Consecutive column sites re-use each later weight as the next site's
old weight, and the missing successor at the end has weight zero. -/
theorem column_sum (xs : List Site) (first : Nat)
    (consistent : (first::xs.map Site.later)=(xs.map Site.old)++[0]) :
    total xs (fun x=>(x.later:Int))≤total xs (fun x=>(x.old:Int)) := by
  have same:=congrArg (fun ys : List Nat=>(ys.map Int.ofNat).sum) consistent
  simp [total,List.sum_append,List.map_map,Function.comp_def] at same ⊢
  omega

end DequeSignedRows
