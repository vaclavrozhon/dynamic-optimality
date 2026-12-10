import SplayTraversal.HistoricalRows
import SplayTraversal.FringeMates
import Mathlib.Tactic

/-! Native top-down lower holders and the two ends of a consecutive
    run of upper search vertices. The lower key about to retire can
    sponsor at most two such boundary contacts. -/
namespace SplayTraversal.Physical.GapHolder
open SplayTree BinaryTree Classical
noncomputable section

def whereLower (y : Nat) (old : Option Nat) : BinaryTree Nat → Option Nat
  | .nil => old
  | .node k l r =>
    if y=k then old else if y<k then whereLower y old l else whereLower y (some k) r

def prior (x : Nat) (old : Option Nat) : List Nat → List (Nat × Option Nat)
  | [] => []
  | k::ks => (k,old)::prior x (if k<x then some k else old) ks

theorem prior_keys (x : Nat) (a : List Nat) (p : Option Nat) :
    (prior x p a).map Prod.fst=a := by
  induction a generalizing p with
  | nil => rfl
  | cons z zs ih => simp [prior,ih]

private theorem prior_mem {x y : Nat} {h p : Option Nat} {a : List Nat}
    (seen : (y,h)∈prior x p a) : y∈a := by
  rw [← prior_keys x a p]
  exact List.mem_map.mpr ⟨_,seen,rfl⟩

theorem actual {T : BinaryTree Nat} (bst : T.IsBST) (x : Nat) (old : Option Nat)
    {y : Nat} {h : Option Nat} (m : (y,h) ∈ prior x old (visited T x)) :
    whereLower y old T = h := by
  induction T generalizing old with
  | nil => simp [visited,prior] at m
  | node k l r il ir =>
    by_cases same : x=k
    · simp [visited,same,prior] at m
      obtain ⟨rfl,rfl⟩:=m
      simp [whereLower]
    · by_cases left : x<k
      · have path : visited (.node k l r) x=k::visited l x := by simp [visited,same,left]
        rw [path] at m
        simp only [prior,ite_eq_right left.not_gt,List.mem_cons,Prod.mk.injEq] at m
        rcases m with ⟨rfl,rfl⟩|low
        · simp [whereLower]
        · have sub:=il (IsBST_left_of_IsBST bst) old low
          have lt:=lt_of_IsBST_left _ _ _ bst (visited_mem (prior_mem low))
          simpa [whereLower,lt.ne,lt] using sub
      · have right : k<x := by omega
        have path : visited (.node k l r) x=k::visited r x := by simp [visited,same,left]
        rw [path] at m
        simp only [prior,ite_eq_left right,List.mem_cons,Prod.mk.injEq] at m
        rcases m with ⟨rfl,rfl⟩|high
        · simp [whereLower]
        · have sub:=ir (IsBST_right_of_IsBST bst) (some k) high
          have gt:=gt_of_IsBST_right _ _ _ bst (visited_mem (prior_mem high))
          simpa [whereLower,gt.ne',gt.not_gt] using sub

-- Each end event is the preceding upper name and the new lower name. The
-- other field is the physical lower holder of the upper name being left.
structure Closing where
  owner : Option Nat
  upper : Nat
  lower : Nat
  deriving DecidableEq

def endsAt (x : Nat) (old : Option Nat) (prev : Option Nat) : List Nat → List Closing
  | [] => []
  | k::ks =>
    if k<x then (prev.toList.map (fun y => ⟨old,y,k⟩)) ++ endsAt x (some k) none ks
    else endsAt x old (if x<k then some k else none) ks

theorem end_owners (x : Nat) (xs : List Nat) (old prev : Option Nat) :
    ((endsAt x old prev xs).map Closing.owner).Sublist
      (old::(xs.filter (fun z=>decide (z<x))).map some) := by
  induction xs generalizing old prev with
  | nil => simp [endsAt]
  | cons a xs ih =>
    by_cases low : a<x
    · simp only [endsAt,ite_eq_left low,List.map_append,List.filter_cons_of_pos (p:=fun z=>decide (z<x)) (by simpa using low),
        List.map_cons]
      cases prev with
      | none => exact (ih (some a) none).cons _
      | some y => exact (ih (some a) none).cons_cons _
    · simp only [endsAt,ite_eq_right low,List.filter_cons_of_neg (p:=fun z=>decide (z<x)) (by simpa using low)]
      exact ih _ _

theorem end_owners_unique (x : Nat) (xs : List Nat) (nd : xs.Nodup) :
    ((endsAt x none none xs).map Closing.owner).Nodup := by
  apply (end_owners x xs none none).nodup
  apply List.nodup_cons.mpr
  refine ⟨by simp,?_⟩
  exact (nd.filter _).map (fun _ _ => Option.some.inj)

theorem native_end_owners {T : BinaryTree Nat} (bst : T.IsBST) (x : Nat) :
    ((endsAt x none none (visited T x)).map Closing.owner).Nodup :=
  end_owners_unique x _ (visited_nodup x bst)

end
end SplayTraversal.Physical.GapHolder
#print axioms SplayTraversal.Physical.GapHolder.actual
#print axioms SplayTraversal.Physical.GapHolder.native_end_owners
