import SplayTraversal.FringeContour
import SplayTraversal.Lifetime

namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath
open BinaryTree SplayTree SplayTraversal.Physical

def inRange (lo hi k : Nat) : Bool := decide (lo≤k ∧ k≤hi)

def hitsIn (lo hi : Nat) (T : BinaryTree Nat) (x : Nat) : List Nat :=
  (visited T x).filter (inRange lo hi)

private theorem below_empty {lo hi : Nat} (T : BinaryTree Nat) (x : Nat)
    (lower : ∀y∈T,y<lo) : hitsIn lo hi T x=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨hit,range⟩:=List.mem_filter.mp hy
  have bot:=lower y (visited_mem hit)
  simp [inRange] at range
  omega

private theorem above_empty {lo hi : Nat} (T : BinaryTree Nat) (x : Nat)
    (upper : ∀y∈T,hi<y) : hitsIn lo hi T x=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨hit,range⟩:=List.mem_filter.mp hy
  have top:=upper y (visited_mem hit)
  simp [inRange] at range
  omega

theorem prefix_from_left {x lo hi : Nat} (T : BinaryTree Nat)
    (bst : T.IsBST) (out : x<lo) (bounds : lo≤hi) :
    (hitsIn lo hi T x).IsPrefix (leftSpine (clip lo hi T)) := by
  induction T with
  | nil => exact ⟨[],rfl⟩
  | node k l r il ir =>
    have bl:=IsBST_left_of_IsBST bst
    have br:=IsBST_right_of_IsBST bst
    by_cases small : k<lo
    · by_cases eq : x=k
      · subst k; simp [hitsIn,visited,inRange,small.not_ge]
      · by_cases xl : x<k
        · have none:=below_empty (hi:=hi) l x (fun y hy=>lt_trans (lt_of_IsBST_left _ _ _ bst hy) small)
          have skip : inRange lo hi k=false := by simp [inRange,small.not_ge]
          change (visited l x).filter (inRange lo hi)=[] at none
          simp [hitsIn,visited,eq,xl,skip,none]
        · simpa [hitsIn,visited,eq,xl,inRange,small.not_ge,clip,small] using ir br
    · by_cases high : hi<k
      · have xl : x<k := by omega
        simpa [hitsIn,visited,xl.ne,xl,inRange,high.not_ge,clip,small,high] using il bl
      · have xl : x<k := by omega
        obtain ⟨ys,e⟩ := il bl
        refine ⟨ys,?_⟩
        simpa [hitsIn,visited,xl.ne,xl,inRange,show lo≤k by omega,show k≤hi by omega,
          clip,small,high,leftSpine] using congrArg (List.cons k) e

theorem prefix_from_right {x lo hi : Nat} (T : BinaryTree Nat)
    (bst : T.IsBST) (out : hi<x) (bounds : lo≤hi) :
    (hitsIn lo hi T x).IsPrefix (rightSpine (clip lo hi T)) := by
  induction T with
  | nil => exact ⟨[],rfl⟩
  | node k l r il ir =>
    have bl:=IsBST_left_of_IsBST bst
    have br:=IsBST_right_of_IsBST bst
    by_cases small : k<lo
    · have kx : k<x := by omega
      simpa [hitsIn,visited,kx.ne',kx.not_gt,inRange,small.not_ge,clip,small] using ir br
    · by_cases high : hi<k
      · by_cases eq : x=k
        · subst k; simp [hitsIn,visited,inRange,high.not_ge]
        · by_cases xl : x<k
          · simpa [hitsIn,visited,eq,xl,inRange,high.not_ge,clip,small,high] using il bl
          · have none:=above_empty (lo:=lo) r x (fun y hy=>lt_trans high (gt_of_IsBST_right _ _ _ bst hy))
            have skip : inRange lo hi k=false := by simp [inRange,high.not_ge]
            change (visited r x).filter (inRange lo hi)=[] at none
            simp [hitsIn,visited,eq,xl,skip,none]
      · have kx : k<x := by omega
        obtain ⟨ys,e⟩ := ir br
        refine ⟨ys,?_⟩
        simpa [hitsIn,visited,kx.ne',kx.not_gt,inRange,show lo≤k by omega,show k≤hi by omega,
          clip,small,high,rightSpine] using congrArg (List.cons k) e

theorem visit_surface {x lo hi z : Nat} (T : BinaryTree Nat)
    (bst : T.IsBST) (out : x<lo ∨ hi<x) (bounds : lo≤hi)
    (hit : z∈hitsIn lo hi T x) : OnSurface z (clip lo hi T) := by
  rcases out with left|right
  · exact .inr ((prefix_from_left T bst left bounds).subset hit)
  · exact .inl ((prefix_from_right T bst right bounds).subset hit)

theorem seq_surface {m lo hi z : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (bounds : lo≤hi) (s i : Fin (m+1))
    (leTime : s ≤ i) (exterior : ∀j : Fin m,s.val ≤ j.val → j.val < i.val → w j<lo ∨ hi<w j)
    (present : OnSurface z (clip lo hi (splaySeq T w i))) :
    OnSurface z (clip lo hi (splaySeq T w s)) := by
  induction i using Fin.induction with
  | zero => have e : s=0 := Fin.ext (by simpa using leTime); simpa [e] using present
  | succ i ih =>
    by_cases e : s=i.succ
    · simpa [e] using present
    · have prev : s ≤ i.castSucc := by
        have hn : s.val ≠ i.val+1 := by intro eq; apply e; exact Fin.ext eq
        change s.val ≤ i.val
        change s.val ≤ i.val+1 at leTime
        omega
      apply ih prev (fun j sj ji=>exterior j sj (by exact ji.trans (Nat.lt_succ_self i.val)))
      apply surface_splay (splaySeq T w i.castSucc) (seq_bst bst _ _) (seq_member (has i) _ _)
        (exterior i prev (Nat.lt_succ_self _)) bounds
      rwa [←splaySeq_succ]

#print axioms visit_surface
#print axioms seq_surface
end SplayTraversal.Fringe
