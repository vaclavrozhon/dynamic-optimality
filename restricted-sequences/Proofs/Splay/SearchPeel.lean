import Splay.SearchSkeleton

/-! Exact ordinary successful searches with one guard per side. Keeping the
most recently accessed endpoint as the new guard absorbs the previous guard
in an opaque extreme subtree and leaves every unvisited key represented. -/
namespace SplaySearch
open BinaryTree SplayTree
variable {α : Type}

inductive End | left | right
  deriving DecidableEq, Repr

inductive Peel : List α → List (End×α) → Prop
  | done (remaining) : Peel remaining []
  | left {x : α} {rest w} : Peel rest w → Peel (x::rest) ((.left,x)::w)
  | right {x : α} {rest w} : Peel rest w → Peel (rest++[x]) ((.right,x)::w)

structure Active [LinearOrder α] (s T : BinaryTree α) (lo : Option α)
    (remaining : List α) (hi : Option α) : Prop where
  bst : s.IsBST
  inorder : s.toKeyList = lo.toList ++ remaining ++ hi.toList
  represented : Skeleton s T

inductive SkeletonRun [LinearOrder α] :
    BinaryTree α → BinaryTree α → Option α → List α → Option α → List (End×α) → Prop
  | done {s T lo r hi} (state : Active s T lo r hi) : SkeletonRun s T lo r hi []
  | left {s T A B lo x r hi w} (state : Active s T lo (x::r) hi)
      (frames : (descend s x).2.length=(descend T x).2.length) (root : splay s x=.node x A B)
      (next : SkeletonRun (.node x .nil B) (splay T x) (some x) r hi w) :
      SkeletonRun s T lo (x::r) hi ((.left,x)::w)
  | right {s T A B lo x r hi w} (state : Active s T lo (r++[x]) hi)
      (frames : (descend s x).2.length=(descend T x).2.length) (root : splay s x=.node x A B)
      (next : SkeletonRun (.node x A .nil) (splay T x) lo r (some x) w) :
      SkeletonRun s T lo (r++[x]) hi ((.right,x)::w)

private theorem split_at_unique {x : α} {l r L R : List α} (unique : (l++x::r).Nodup)
    (eq : l++x::r = L++x::R) : l=L ∧ r=R := by
  induction l generalizing L with
  | nil =>
    cases L with
    | nil => simpa using eq
    | cons k L =>
      obtain ⟨rfl,same⟩:=List.cons.inj eq
      have hm : x∈r := by rw [same];simp
      exact False.elim ((List.nodup_cons.mp unique).1 hm)
  | cons k l ih =>
    cases L with
    | nil =>
      obtain ⟨rfl,_⟩:=List.cons.inj eq
      exact False.elim ((List.nodup_cons.mp unique).1 (by simp))
    | cons k' L =>
      obtain ⟨rfl,tail⟩:=List.cons.inj eq
      obtain ⟨rfl,rfl⟩:=ih (List.nodup_cons.mp unique).2 tail
      exact ⟨rfl,rfl⟩

private theorem keepRight {A B T : BinaryTree α} {x : α} (h : Skeleton (.node x A B) T) :
    Skeleton (.node x .nil B) T := by
  cases h with | node _ hr => exact .node (.empty _) hr

private theorem keepLeft {A B T : BinaryTree α} {x : α} (h : Skeleton (.node x A B) T) :
    Skeleton (.node x A .nil) T := by
  cases h with | node hl _ => exact .node hl (.empty _)

theorem Peel.run [LinearOrder α] {r : List α} {w : List (End×α)} (p : Peel r w)
    {s T : BinaryTree α} {lo hi : Option α} (state : Active s T lo r hi) :
    SkeletonRun s T lo r hi w := by
  induction p generalizing s T lo hi with
  | done => exact .done state
  | @left x r w _ ih =>
    have mem : x∈s := BinaryTree.mem_iff_mem_toKeyList.mpr (by rw [state.inorder];simp)
    obtain ⟨fees,cover⟩:=state.represented.search state.bst mem
    obtain ⟨A,B,root⟩:=splay_root_of_contains' s x state.bst mem
    have ord := IsBST_splay s x state.bst
    have same := (toKeyList_splay s x).trans state.inorder
    rw [root] at same cover ord
    have sep : A.toKeyList++x::B.toKeyList=lo.toList++x::(r++hi.toList) := by
      simpa [List.append_assoc] using same
    have unique : (A.toKeyList++x::B.toKeyList).Nodup := by
      have sorted := (IsBST_iff_toKeyList_sorted _).mp ord
      simpa [List.append_assoc] using sorted.nodup
    obtain ⟨_,tail⟩:=split_at_unique unique sep
    refine .left state fees root (ih ⟨?_,?_,?_⟩)
    · cases ord with | node lb ub _ rb => exact .node lb ub (.nil ..) rb
    · simp [tail]
    · exact keepRight cover
  | @right x r w _ ih =>
    have mem : x∈s := BinaryTree.mem_iff_mem_toKeyList.mpr (by rw [state.inorder];simp)
    obtain ⟨fees,cover⟩:=state.represented.search state.bst mem
    obtain ⟨A,B,root⟩:=splay_root_of_contains' s x state.bst mem
    have ord := IsBST_splay s x state.bst
    have same := (toKeyList_splay s x).trans state.inorder
    rw [root] at same cover ord
    have sep : A.toKeyList++x::B.toKeyList=(lo.toList++r)++x::hi.toList := by
      simpa [List.append_assoc] using same
    have unique : (A.toKeyList++x::B.toKeyList).Nodup := by
      have sorted := (IsBST_iff_toKeyList_sorted _).mp ord
      simpa [List.append_assoc] using sorted.nodup
    obtain ⟨head,_⟩:=split_at_unique unique sep
    refine .right state fees root (ih ⟨?_,?_,?_⟩)
    · cases ord with | node lb ub la _ => exact .node lb ub la (.nil ..)
    · simp [head]
    · exact keepLeft cover

theorem initial_run [LinearOrder α] (t : BinaryTree α) (ordered : t.IsBST)
    {w : List (End×α)} (p : Peel t.toKeyList w) : SkeletonRun t t none t.toKeyList none w :=
  p.run ⟨ordered,by simp,Skeleton.identity t⟩

end SplaySearch
