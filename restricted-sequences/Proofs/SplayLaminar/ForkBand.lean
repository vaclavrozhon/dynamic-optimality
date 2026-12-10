module
public import SplayLaminar.Intervals
public import SplayLaminar.Preorder
import Mathlib.Tactic

/-! Each selected rank is a singleton label. Consecutive runs between
these ranks receive the even labels. The rank hull of a true subtree
therefore contains exactly the desired physical interval between forks. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary Finset Classical
noncomputable section

def prior (D : Finset Nat) (x : Nat) := (D.filter (·<x)).card
def color (D : Finset Nat) (x : Nat) := 2*prior D x + if x∈D then 1 else 0

theorem prior_mono (D : Finset Nat) : Monotone (prior D) := by
  intro x y xy
  apply card_le_card
  intro v vm
  exact mem_filter.2 ⟨(mem_filter.1 vm).1,((mem_filter.1 vm).2).trans_le xy⟩

theorem prior_lt {D : Finset Nat} {x y : Nat} (xm : x∈D) (xy : x<y) : prior D x<prior D y := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.2
  refine ⟨fun v vm=>mem_filter.2 ⟨(mem_filter.1 vm).1,((mem_filter.1 vm).2).trans xy⟩,?_⟩
  intro eq
  have inside : x∈D.filter (·<y) := mem_filter.2 ⟨xm,xy⟩
  rw [←eq] at inside
  exact (lt_irrefl x) (mem_filter.1 inside).2

theorem color_strict {D : Finset Nat} {x y : Nat} (xy : x<y) (endp : x∈D ∨ y∈D) :
    color D x<color D y := by
  by_cases xm : x∈D
  · have strict := prior_lt xm xy
    by_cases ym : y∈D <;> simp only [color,if_pos,if_neg,xm,ym,Nat.add_zero] <;> omega
  · have ym := endp.resolve_left xm
    have ok := prior_mono D xy.le
    simp only [color,if_neg xm,if_pos ym,Nat.add_zero]
    omega

theorem color_mono (D : Finset Nat) : Monotone (color D) := by
  intro x y xy
  rcases xy.eq_or_lt with rfl|lt
  · rfl
  by_cases some : x∈D ∨ y∈D
  · exact (color_strict lt some).le
  have nx : x∉D := fun h=>some (.inl h)
  have ny : y∉D := fun h=>some (.inr h)
  have p := prior_mono D lt.le
  simp only [color,if_neg nx,if_neg ny,Nat.add_zero]
  omega

theorem color_live (D : Finset Nat) (x : Nat) : color D x<2*D.card+1 := by
  unfold color prior
  by_cases xm : x∈D
  · have str : (D.filter (·<x)).card<D.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _,?_⟩
      intro eq
      have m := xm
      rw [←eq] at m
      exact (lt_irrefl x) (mem_filter.1 m).2
    simp only [if_pos xm];omega
  · have weak := card_filter_le D (fun v=>v<x)
    simp only [if_neg xm,Nat.add_zero];omega

def forks (D : Finset Nat) (q : Request) := D.filter (fun x=>x∈q.tree)
def hull (D : Finset Nat) (q : Request) : Band := if h:(forks D q).Nonempty then
  ⟨color D ((forks D q).min' h),color D ((forks D q).max' h)+1⟩ else ⟨0,0⟩

theorem hull_end {D : Finset Nat} {q : Request} (h : (forks D q).Nonempty) :
    (hull D q).lo=color D ((forks D q).min' h) ∧
    (hull D q).hi=color D ((forks D q).max' h)+1 := by
  simp only [hull,dif_pos h,and_self]

theorem hull_valid {D : Finset Nat} {q : Request} (h : (forks D q).Nonempty) :
    (hull D q).Valid (2*D.card+1) := by
  obtain ⟨l,r⟩ := hull_end h
  have order := color_mono D ((forks D q).min'_le _ ((forks D q).max'_mem h))
  have high := color_live D ((forks D q).max' h)
  exact ⟨by omega,by omega⟩

theorem fork_inside {D : Finset Nat} {q : Request} {x : Nat} (xm : x∈forks D q) :
    (hull D q).Has (color D x) := by
  have pos : (forks D q).Nonempty := ⟨_,xm⟩
  obtain ⟨l,r⟩ := hull_end pos
  exact ⟨l ▸ color_mono D ((forks D q).min'_le x xm),
    r ▸ Nat.lt_succ_of_le (color_mono D ((forks D q).le_max' x xm))⟩

theorem hull_sound {D : Finset Nat} {Q : BinaryTree Nat} (bst : Q.IsBST) {q : Request}
    (qm : q∈requests Q) {x : Nat} (all : x∈Q) (has : (hull D q).Has (color D x)) : x∈q.tree := by
  by_cases pos : (forks D q).Nonempty
  · obtain ⟨lo,hi⟩ := hull_end pos
    have a := (forks D q).min'_mem pos
    have z := (forks D q).max'_mem pos
    apply whole_convex bst (request_branch qm) (mem_filter.1 a).2 (mem_filter.1 z).2 all
    · by_contra! no
      have strict := color_strict no (Or.inr (mem_filter.1 a).1)
      have lower := has.1
      omega
    · by_contra! no
      have strict := color_strict no (Or.inl (mem_filter.1 z).1)
      have upper := has.2
      omega
  · have empty : (hull D q).hi=0 := by simp [hull,pos]
    have contra := has.2;omega

theorem hull_order {D : Finset Nat} {a b : Request} (broad : WholeSubtree b.tree a.tree)
    (pos : (forks D b).Nonempty) : (hull D b).Within (hull D a) := by
  have sub : forks D b ⊆ forks D a := by
    intro x xm
    exact mem_filter.2 ⟨(mem_filter.1 xm).1,broad.key_mem (mem_filter.1 xm).2⟩
  have ap := pos.mono sub
  obtain ⟨alo,ahi⟩ := hull_end ap
  obtain ⟨blo,bhi⟩ := hull_end pos
  have aa := color_mono D ((forks D a).min'_le _ (sub ((forks D b).min'_mem pos)))
  have b' := color_mono D ((forks D a).le_max' _ (sub ((forks D b).max'_mem pos)))
  exact ⟨by omega,by omega⟩

theorem hull_overlap {D : Finset Nat} {Q : BinaryTree Nat} (bst : Q.IsBST) {a b : Request}
    (am : a∈requests Q) (bm : b∈requests Q) (pa : (forks D a).Nonempty)
    (pb : (forks D b).Nonempty) (join : (hull D a).Joins (hull D b)) :
    ∃x,x∈a.tree ∧ x∈b.tree := by
  wlog order : (hull D a).lo≤(hull D b).lo generalizing a b
  · have swap := this bm am pb pa ⟨join.2,join.1⟩ (Nat.le_of_not_ge order)
    obtain ⟨x,h,t⟩ := swap
    exact ⟨x,t,h⟩
  let x := (forks D b).min' pb
  have xm := (mem_filter.1 ((forks D b).min'_mem pb)).2
  refine ⟨x,hull_sound (D:=D) bst am ((request_branch bm).key_mem xm) ?_,xm⟩
  have eq : (hull D b).lo=color D x := (hull_end pb).1
  exact ⟨eq ▸ order,eq ▸ join.2⟩

#print axioms hull_sound
#print axioms hull_overlap
end
end SplayLaminar.Preorder
