module
public import SplayLaminar.ForkBand
import Mathlib.Tactic

/-! Within a true input subtree there are at most two distinct gap
labels outside the hull of its retained forks. This holds for arbitrary
subsets of physically visited ranks on the row. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary Finset Classical
noncomputable section

theorem gap_constant {Q : BinaryTree Nat} (bst : Q.IsBST) {q : Request} (qm : q∈requests Q)
    {D : Finset Nat} (on_input : ∀d∈D,d∈Q) {x y : Nat}
    (xm : x∈q.tree) (ym : y∈q.tree)
    (gap : ∀ d∈forks D q, ¬(min x y≤d ∧ d ≤ max x y)) : color D x=color D y := by
  wlog order : x≤y generalizing x y
  · exact (this ym xm (fun d dm=>by simpa only [min_comm y x,max_comm y x] using gap d dm)
      (Nat.le_of_not_ge order)).symm
  have clear {d : Nat} (mem : d∈D) (xd : x≤d) (dy : d≤y) : False :=
    gap d (mem_filter.2 ⟨mem,whole_convex bst (request_branch qm) xm ym (on_input d mem) xd dy⟩)
      ⟨(min_le_left x y).trans xd,dy.trans (le_max_right _ _)⟩
  have nx : x∉D := fun m=>clear m le_rfl order
  have ny : y∉D := fun m=>clear m order le_rfl
  have initialRanks : D.filter (·<x)=D.filter (·<y) := by
    ext d;constructor
    · intro m
      exact mem_filter.2 ⟨(mem_filter.1 m).1,(mem_filter.1 m).2.trans_le order⟩
    · intro m
      refine mem_filter.2 ⟨(mem_filter.1 m).1,?_⟩
      by_contra! xd
      exact clear (mem_filter.1 m).1 xd (mem_filter.1 m).2.le
  simp only [color,if_neg nx,if_neg ny,Nat.add_zero,prior,initialRanks]

theorem outside_two {Q : BinaryTree Nat} (bst : Q.IsBST) {q : Request} (qm : q∈requests Q)
    (A D : Finset Nat) (fits : ∀x∈A,x∈q.tree) (forksLive : ∀d∈D,d∈Q) :
    ((A.image (color D)).filter (fun c=>¬(hull D q).Has c)).card ≤ 2 := by
  let F := hull D q
  let C := (A.image (color D)).filter (fun c=>¬F.Has c)
  have eqSide {a b : Nat} (am : a∈C) (bm : b∈C) (side : (a<F.lo ↔ b<F.lo)) : a=b := by
    obtain ⟨ga,oa⟩ := mem_filter.1 am
    obtain ⟨gb,ob⟩ := mem_filter.1 bm
    obtain ⟨x,xm,rfl⟩ := mem_image.1 ga
    obtain ⟨y,ym,rfl⟩ := mem_image.1 gb
    apply gap_constant bst qm forksLive (fits _ xm) (fits _ ym)
    intro d dm interval
    have middle := fork_inside dm
    have low : F.lo≤color D d := middle.1
    have high : color D d<F.hi := middle.2
    rcases le_total x y with xy|yx
    · have lo := color_mono D (show x≤d by simpa only [min_eq_left xy] using interval.1)
      have hi := color_mono D (show d≤y by simpa only [max_eq_right xy] using interval.2)
      by_cases start : color D x<F.lo
      · exact (Nat.not_lt_of_ge (low.trans hi)) (side.1 start)
      · exact oa ⟨Nat.le_of_not_gt start,lo.trans_lt high⟩
    · have lo := color_mono D (show y≤d by simpa only [min_eq_right yx] using interval.1)
      have hi := color_mono D (show d≤x by simpa only [max_eq_left yx] using interval.2)
      by_cases start : color D y<F.lo
      · exact (Nat.not_lt_of_ge (low.trans hi)) (side.2 start)
      · exact ob ⟨Nat.le_of_not_gt start,lo.trans_lt high⟩
  have bound : C.card≤(univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun c:Nat=>decide (c<F.lo)) (fun _ _=>mem_univ _)
    intro a am b bm eq
    exact eqSide am bm (by simpa using eq)
  simpa using bound

#print axioms outside_two
end
end SplayLaminar.Preorder
