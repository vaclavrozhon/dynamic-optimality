import AlgoLib.DataStructures.SplayTree.Correctness
import Splay.CompilerNative
import Mathlib.Tactic

/-! Exact pairing of the genuine bottom-up search frames after interval
restriction. On a path preorder the forgotten extreme keys can introduce
singleton groups while the remaining double rotations keep their usual
orientation. The declarations in this file live outside the ordinary deque
proof and use its binary tree only as a target datatype. -/
namespace DequeSplay.StaticPath
open SplayTree

/-- Recursively project the ordered key interval onto a full binary tree. -/
def clip (lo hi : Nat) : BinaryTree Nat→Tree
  | .nil => .nil
  | .node x l r => if x<lo then clip lo hi r else if hi<x then clip lo hi l
      else .node x (clip lo hi l) (clip lo hi r)

structure Piece where
  key : Nat
  side : Tree

inductive Group where
  | single (a : Piece)
  | double (inner outer : Piece)

def beforeGroup (t : Tree) : Group→Tree
  | .single a => .node a.key t a.side
  | .double a b => .node b.key (.node a.key t a.side) b.side

def afterGroup (t : Tree) : Group→Tree
  | .single a => .node a.key t a.side
  | .double a b => .node a.key t (.node b.key a.side b.side)

def activePiece (x hi : Nat) (f : Frame Nat) : Option Piece :=
  if x<f.key ∧ f.key≤hi then some ⟨f.key,clip (x+1) hi f.sibling⟩ else none

def groupOf : Option Piece→Option Piece→List Group
  | none, none => []
  | some a, none | none, some a => [.single a]
  | some a,some b => [.double a b]

def groups (x hi : Nat) : List (Frame Nat)→List Group
  | [] => []
  | [f] => groupOf (activePiece x hi f) none
  | f::g::fs => groupOf (activePiece x hi f) (activePiece x hi g) ++ groups x hi fs

def Direction (x : Nat) (f : Frame Nat) : Prop :=
  (f.dir=.L → x<f.key) ∧ (f.dir=.R → f.key<x)

def LeftOrder (f g : Frame Nat) : Prop := f.dir=.L → g.dir=.L → f.key<g.key

private def zig (f : Frame Nat) (c : BinaryTree Nat) := f.dir.bringUp (f.attach c)
private def zig2 (f g : Frame Nat) (c : BinaryTree Nat) :=
  if f.dir=g.dir then g.dir.bringUp (g.dir.bringUp (g.attach (f.attach c)))
  else g.dir.bringUp (applyChild g.dir f.dir.bringUp (g.attach (f.attach c)))

theorem projected_zig {x hi} (f : Frame Nat) (df : Direction x f) (L R : BinaryTree Nat) :
    ∃A B, zig f (.node x L R)=.node x A B ∧
      clip (x+1) hi B=(groupOf (activePiece x hi f) none).foldl afterGroup (clip (x+1) hi R) := by
  rcases f with ⟨d,k,S⟩
  cases d
  · have lo : x<k := df.1 rfl
    by_cases high : k≤hi
    · simp [zig,Frame.attach,Dir.bringUp,BinaryTree.rotateRight,activePiece,lo,high,
        show ¬ k<x+1 by omega,show ¬hi<k by omega,clip,groupOf,afterGroup]
    · simp [zig,Frame.attach,Dir.bringUp,BinaryTree.rotateRight,activePiece,lo,high,
        show ¬ k<x+1 by omega,show hi<k by omega,clip,groupOf]
  · have lo : k<x := df.2 rfl
    simp [zig,Frame.attach,Dir.bringUp,BinaryTree.rotateLeft,activePiece,show ¬x<k by omega,groupOf]

theorem projected_pair {x hi} (f g : Frame Nat)
    (df : Direction x f) (dg : Direction x g) (both : LeftOrder f g) (L R : BinaryTree Nat) :
    ∃A B, zig2 f g (.node x L R)=.node x A B ∧
      clip (x+1) hi B=(groupOf (activePiece x hi f) (activePiece x hi g)).foldl
        afterGroup (clip (x+1) hi R) := by
  rcases f with ⟨d,k,S⟩
  rcases g with ⟨e,j,T⟩
  cases d <;> cases e
  · have xk : x<k := df.1 rfl
    have kj : k<j := both rfl rfl
    by_cases jh : j≤hi
    · simp [zig2,Frame.attach,Dir.bringUp,BinaryTree.rotateRight,activePiece,clip,groupOf,afterGroup,
        xk,show x<j by omega,show k≤hi by omega,jh,show ¬k<x+1 by omega,show ¬j<x+1 by omega,
        show ¬hi<k by omega,show ¬hi<j by omega]
    · by_cases kh : k≤hi
      · simp [zig2,Frame.attach,Dir.bringUp,BinaryTree.rotateRight,activePiece,clip,groupOf,afterGroup,
          xk,show x<j by omega,kh,jh,show ¬k<x+1 by omega,show ¬j<x+1 by omega,
          show ¬hi<k by omega,show hi<j by omega]
      · simp [zig2,Frame.attach,Dir.bringUp,BinaryTree.rotateRight,activePiece,clip,groupOf,
          xk,show x<j by omega,kh,jh,show ¬k<x+1 by omega,show hi<k by omega]
  · have xk : x<k := df.1 rfl
    have jx : j<x := dg.2 rfl
    by_cases kh : k≤hi
    · simp [zig2,Frame.attach,Dir.bringUp,applyChild,BinaryTree.rotateRight,BinaryTree.rotateLeft,
        activePiece,clip,groupOf,afterGroup,xk,kh,show ¬x<j by omega,show ¬k<x+1 by omega,show ¬hi<k by omega]
    · simp [zig2,Frame.attach,Dir.bringUp,applyChild,BinaryTree.rotateRight,BinaryTree.rotateLeft,
        activePiece,clip,groupOf,xk,kh,show ¬x<j by omega,show ¬k<x+1 by omega,show hi<k by omega]
  · have kx : k<x := df.2 rfl
    have xj : x<j := dg.1 rfl
    by_cases jh : j≤hi
    · simp [zig2,Frame.attach,Dir.bringUp,applyChild,BinaryTree.rotateRight,BinaryTree.rotateLeft,
        activePiece,clip,groupOf,afterGroup,xj,jh,show ¬x<k by omega,show ¬j<x+1 by omega,show ¬hi<j by omega]
    · simp [zig2,Frame.attach,Dir.bringUp,applyChild,BinaryTree.rotateRight,BinaryTree.rotateLeft,
        activePiece,clip,groupOf,xj,jh,show ¬x<k by omega,show ¬j<x+1 by omega,show hi<j by omega]
  · have kx : k<x := df.2 rfl
    have jx : j<x := dg.2 rfl
    simp [zig2,Frame.attach,Dir.bringUp,BinaryTree.rotateLeft,activePiece,groupOf,
      show ¬x<k by omega,show ¬x<j by omega]

theorem search_cascade {x hi} (fs : List (Frame Nat))
    (dirs : ∀ f∈fs,Direction x f) (order : fs.Pairwise LeftOrder) (l r : BinaryTree Nat) :
    clip (x+1) hi (splayUp (.node x l r) fs) = (groups x hi fs).foldl afterGroup (clip (x+1) hi r) := by
  induction fs using List.twoStepInduction generalizing l r with
  | nil => simp [splayUp,groups,clip]
  | singleton f =>
    obtain ⟨a,b,eq,out⟩ := projected_zig (x:=x) (hi:=hi) f (dirs _ List.mem_cons_self) l r
    change clip (x+1) hi (zig f _) = _
    rw [eq]
    simpa [clip,groups] using out
  | cons_cons f g fs ih =>
    have ord := List.pairwise_cons.mp order
    obtain ⟨a,b,eq,out⟩ := projected_pair (x:=x) (hi:=hi) f g (dirs _ (by simp))
      (dirs _ (by simp)) (ord.1 _ (by simp)) l r
    change clip (x+1) hi (splayUp (zig2 f g _) fs) = _
    rw [eq,ih (fun w m=>dirs _ (by simp [m])) (List.pairwise_cons.mp ord.2).2 a b]
    simp only [groups,List.foldl_append,out]

end DequeSplay.StaticPath
