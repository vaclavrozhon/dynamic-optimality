import Solution.EmptyingMod1
import Splay.CompilerHistory

/-! The published Google/MWYZ EJECT on a paired right spine.
The input stores the possibly-unmatched root separately. Blocks contain the
remaining consecutive pairs and the actual maximum, which is removed. -/
namespace DequeSplay.RightCompiler.Pinned
open SplayTree
open Solution.EmptyingMod1.EmptyingSimInternal

inductive Blocks (α : Type) where
  | last (q : α) (l : BinaryTree α)
  | pair (a : α) (A : BinaryTree α) (b : α) (B : BinaryTree α) (s : Blocks α)

namespace Blocks
variable {α : Type}

def before : Blocks α→BinaryTree α
  | .last q l => .node q l .nil
  | .pair a A b B s => .node a A (.node b B s.before)

def after : Blocks α→BinaryTree α
  | .last _ l => l
  | .pair a A b B s => .node b (.node a A B) s.after

def finalKey : Blocks α→α
  | .last q _ => q
  | .pair _ _ _ _ s => s.finalKey

def edges : Blocks α→List (α×α)
  | .last .. => []
  | .pair a _ b _ s => s.edges++[(b,a)]

def flatten (ps : List (α×α)) := ps.flatMap (fun p=>[p.1,p.2])

theorem adjacent (es : List (α×α)) (l : List α) :
    adjacentPairs (flatten es++l)=es++adjacentPairs l := by
  induction es with
  | nil => simp [flatten]
  | cons p es ih => obtain ⟨u,v⟩:=p;simp [flatten,adjacentPairs] at ih ⊢;exact ih

theorem bottom (s : Blocks α) :
    rightSpineBottomUp s.before=s.finalKey::flatten s.edges := by
  induction s with
  | last => simp [rightSpineBottomUp,before,rightSpine,finalKey,flatten,edges]
  | pair a A b B s ih =>
    simp only [rightSpineBottomUp] at ih ⊢
    simp [before,rightSpine,List.reverse_cons,ih,finalKey,edges,flatten,List.flatMap_append,List.append_assoc]

theorem before_ne (s : Blocks α) : s.before≠.nil := by cases s <;> simp [before]

theorem parent_mem {u v : α} (s : Blocks α) (h : (u,v)∈s.edges) : v∈s.before := by
  induction s with
  | last => simp [edges] at h
  | pair a A b B s ih =>
    rcases List.mem_append.mp h with old|new
    · exact .right (.right (ih old))
    · have vv : v=a:=congrArg Prod.snd (List.mem_singleton.mp new)
      subst v
      exact .here

private def sweeps [LinearOrder α] (t : BinaryTree α) (ps : List (α×α)) :=
  ps.foldl (fun t e => rotateLeftEdge t e.1 e.2) t

private theorem under [LinearOrder α] (a : α) (A : BinaryTree α) (ps : List (α×α))
    (all : ∀e∈ps,a<e.2) (t : BinaryTree α) :
    sweeps (.node a A t) ps=.node a A (sweeps t ps) := by
  induction ps generalizing t with
  | nil => rfl
  | cons e ps ih =>
    have lt:=all e (by simp)
    have oth : ¬e.2<a:=not_lt.mpr (le_of_lt lt)
    simp only [sweeps,List.foldl_cons,rotateLeftEdge,oth,lt,ite_false,ite_true]
    exact ih (fun f mem=>all f (List.mem_cons_of_mem _ mem)) _

private theorem splice_outer (a : α) (A t : BinaryTree α) (h : t≠.nil) :
    spliceMax (.node a A t)=.node a A (spliceMax t) := by cases t <;> simp_all [spliceMax]

private theorem eval [LinearOrder α] (s : Blocks α) (bst : s.before.IsBST) :
    sweeps (spliceMax s.before) s.edges=s.after := by
  induction s with
  | last => simp [before,after,edges,sweeps,spliceMax]
  | pair a A b B s ih =>
    change (BinaryTree.node a A (.node b B s.before)).IsBST at bst
    have hb:=BinaryTree.IsBST_right_of_IsBST bst
    have ha : ∀e∈s.edges,a<e.2 := by
      intro e m
      exact BinaryTree.gt_of_IsBST_right _ _ _ bst (.right (s.parent_mem (u:=e.1) (v:=e.2) m))
    have hbb : ∀e∈s.edges,b<e.2 := by
      intro e m
      exact BinaryTree.gt_of_IsBST_right _ _ _ hb (s.parent_mem (u:=e.1) (v:=e.2) m)
    simp only [before,after,edges]
    rw [splice_outer _ _ _ (by simp),splice_outer _ _ _ s.before_ne]
    simp only [sweeps,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change rotateLeftEdge (sweeps (.node a A (.node b B (spliceMax s.before))) s.edges) b a=_
    rw [under _ _ _ ha,under _ _ _ hbb,ih (BinaryTree.IsBST_right_of_IsBST hb)]
    simp [rotateLeftEdge]

theorem eject [LinearOrder α] (s : Blocks α) (bst : s.before.IsBST) :
    ejectCascade s.before=s.after := by
  have pairs : adjacentPairs (flatten s.edges)=s.edges := by simpa [adjacentPairs] using adjacent s.edges []
  simpa [ejectCascade,ejectCascadePairs,s.bottom,pairs,sweeps] using eval s bst

theorem eject_one [LinearOrder α] (a : α) (A : BinaryTree α) (s : Blocks α) (bst : (BinaryTree.node a A s.before).IsBST) :
    ejectCascade (.node a A s.before)=.node a A s.after := by
  have ha : ∀e∈s.edges,a<e.2 := by
    intro e m
    exact BinaryTree.gt_of_IsBST_right _ _ _ bst (s.parent_mem (u:=e.1) (v:=e.2) m)
  unfold ejectCascade ejectCascadePairs
  have rev : rightSpineBottomUp (.node a A s.before)=s.finalKey::(flatten s.edges++[a]) := by
    have bot:=s.bottom
    simp only [rightSpineBottomUp] at bot ⊢
    simp [rightSpine,bot]
  rw [rev,List.tail_cons,adjacent]
  simp only [adjacentPairs,List.append_nil]
  rw [splice_outer _ _ _ s.before_ne]
  exact (under _ _ _ ha _).trans (congrArg (BinaryTree.node a A) (eval s (BinaryTree.IsBST_right_of_IsBST bst)))

theorem max_before (s : Blocks α) : s.before.maxKey?=some s.finalKey := by
  induction s with
  | last => simp [before,finalKey,BinaryTree.maxKey?]
  | pair a A b B s ih => simp [before,finalKey,BinaryTree.maxKey?,ih]

/-- Every nonempty tree has either an even number of paired frames or one
outer unpaired frame followed by them. -/
theorem cover (t : BinaryTree α) (hne : t≠.nil) :
    (∃s : Blocks α,t=s.before) ∨ (∃ (a : α) (A : BinaryTree α) (s : Blocks α),t=.node a A s.before) := by
  induction t with
  | nil => contradiction
  | node a A r _ ih =>
    by_cases empty : r=.nil
    · subst r;exact .inl ⟨.last a A,rfl⟩
    · rcases ih empty with ⟨s,rfl⟩|⟨b,B,s,rfl⟩
      · exact .inr ⟨a,A,s,rfl⟩
      · exact .inl ⟨.pair a A b B s,rfl⟩
end Blocks
end DequeSplay.RightCompiler.Pinned
