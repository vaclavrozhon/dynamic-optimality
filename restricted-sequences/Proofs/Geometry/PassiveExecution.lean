import Geometry.PassiveFuture
import Mathlib.Data.List.Count

namespace DequeSplit.PassiveFrontier
open DequeHeights DequePathSearch

private theorem map_scan (f : Int→Int) (inc : StrictMono f) (s h : Int) (xs : List Int) :
    (scanFrom s h xs).map f=scanFrom (f s) (f h) (xs.map f) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => simp [scanFrom,inc.lt_iff_lt]; split <;> simp_all

private theorem map_act (f : Int→Int) (inc : StrictMono f) (t : Int) (xs : List Int) (i : Nat) :
    (searchAt t xs i).map f=searchAt (f t) (xs.map f) i := by
  simp only [searchAt,←List.map_drop,←List.map_take]
  cases eq:xs.drop i with
  | nil => simp
  | cons v tail => simp [searchRow,List.map_reverse,map_scan f inc]

private theorem chrono (f : Int→Int) (inc : StrictMono f) (t : Int) (xs : List Int) (ws : List Nat)
    (clock : ∀v,t≤v→f (v+1)=f v+1) : searchCost (f t) (xs.map f) ws=searchCost t xs ws := by
  induction ws generalizing t xs with
  | nil => rfl
  | cons i is ih =>
    simp only [searchCost,←map_act f inc,←clock t le_rfl]
    rw [List.count_map_of_injective _ _ inc.injective,ih]
    intro v h;exact clock v (by omega)

theorem idle (t : Int) (xs : List Int) (ws : List Nat) (old : Below t xs) :
    searchCost (t+1) xs ws=searchCost t xs ws := by
  let f:=fun v:Int=>if v<t then v else v+1
  have inc : StrictMono f:=by intro a b lt;dsimp [f];split <;> split <;> omega
  have keep : xs.map f=xs:=by
    calc xs.map f=xs.map id:=List.map_congr_left (fun x h=>ite_eq_left (old x h))
         _=xs:=List.map_id ..
  have clk : ∀v,t≤v→f (v+1)=f v+1:=by intro v hv; simp [f,show ¬v<t by omega,show ¬v+1<t by omega]
  simpa [f,keep] using chrono f inc t xs ws clk

private def entering (xs : List Int) (i : Nat) : Int :=
  match xs.drop i with
  | [] => 0
  | x::_ => (xs.take i).reverse.foldl max x

def thresholds (t : Int) (xs : List Int) : List Nat→List Int
  | [] => []
  | i::is => entering xs i::thresholds (t+1) (searchAt t xs i) is

theorem thresholds_split (t : Int) (L : List Int) (x : Int) (R : List Int) (ws : List Nat) :
    thresholds t (L++x::R) (L.length::ws)=L.reverse.foldl max x::thresholds (t+1) (searchRow t L x R) ws := by
  simp [thresholds,entering,searchAt_split]

theorem act_below (t : Int) (L : List Int) (x : Int) (R : List Int)
    (old : Below t (L++x::R)) : Below (t+1) (searchRow t L x R) := by
  intro v m
  simp only [searchRow,List.mem_append,List.mem_reverse,List.mem_cons] at m
  rcases m with h|rfl|h
  · apply scan_below t x L.reverse _ v h
    intro w mw;exact old w (List.mem_append_left _ (List.mem_reverse.mp mw))
  · omega
  · apply scan_below t x R _ v h
    intro w mw;exact old w (List.mem_append_right _ (List.mem_cons_of_mem _ mw))

theorem exterior_cost (t : Int) (P D : List Int) (w : List Nat) (valid : ∀i∈w,i<D.length)
    (oldP : Below t P) (oldD : Below t D) :
    searchCost t (P.reverse++D) (w.map (P.length+·))=
      searchCost t D w+bill t (frontier P) (thresholds t D w) := by
  induction w generalizing t P D with
  | nil => rfl
  | cons i w ih =>
    have ri:=valid i (by simp)
    obtain ⟨L,x,R,rfl,li,_⟩:=split_exists i ((D.length-i)-1) D (by omega)
    subst i
    let bound:=L.reverse.foldl max x
    let e:=scanFrom t bound P
    let d:=searchRow t L x R
    have fee:=(scan_count P bound t oldP).symm
    have oldd : Below (t+1) d:=act_below t L x R oldD
    have olde : Below (t+1) e:=scan_below t bound P oldP
    have n : d.length=(L++x::R).length:=by simp [d,searchRow]
    have ep : e.length=P.length:=by simp [e]
    have row : searchAt t (P.reverse++(L++x::R)) (P.length+L.length)=e.reverse++d := by
      simpa [dict,outLeft,outRight,scanBack,e,d,bound,searchRow,List.append_assoc,scanFrom] using
        ordinary_row t P L x R []
    have ex:=ih (t+1) e d (fun i m=>n ▸ valid i (by simp [m])) olde oldd
    rw [ep] at ex
    simp only [List.map_cons,searchCost,row,thresholds,searchAt_split,bill,List.count_append,List.count_reverse]
    rw [ex,show entering (L++x::R) L.length=bound by simp [entering,bound]]
    unfold e at ex ⊢
    rw [scan_frontier P bound t oldP,scan_count P bound t oldP]
    dsimp [d]
    omega

#print axioms exterior_cost
end DequeSplit.PassiveFrontier
