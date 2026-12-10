import Std

/-! Transpose the current left spine of a binary tree to an ordered forest.
Each forest vertex keeps the left spine of its ordinary right subtree
as its child list. Labels in a completed trace are the true removal dates. -/
namespace DequeSplay

inductive Tree where
  | nil
  | node (key : Nat) (left right : Tree)
  deriving DecidableEq, Repr, Inhabited

namespace Tree

def inorder : Tree → List Nat
  | .nil => []
  | .node x l r => l.inorder ++ x :: r.inorder

/-- Actual minimum deletion, using the disjoint-pair form of bottom-up Splay.
The two helpers match MWYZ's descendLeftNat and splayLeftSpineNat. -/
def descend : Tree → List (Nat × Tree) → Tree × List (Nat × Tree)
  | .nil, acc => (.nil,acc)
  | .node _ .nil r, acc => (r,acc)
  | .node x l@(.node ..) r, acc => descend l ((x,r)::acc)

def reassemble : Tree → List (Nat × Tree) → Tree
  | c, [] => c
  | c, [(x,X)] => .node x c X
  | c, (x,X)::(y,Y)::rest => reassemble (.node x c (.node y X Y)) rest

def pop (t : Tree) : Tree := let (c,rs) := t.descend []; c.reassemble rs

def shift : Tree → Tree
  | .node p a (.node y b c) => .node y (.node p a b) c
  | t => t

end Tree

/-- First child/next sibling representation, with increasing preorder. -/
inductive Forest where
  | nil
  | cons (key : Nat) (children rest : Forest)
  deriving DecidableEq, Repr, Inhabited

namespace Forest

def append : Forest → Forest → Forest
  | .nil, bs => bs
  | .cons x X as, bs => .cons x X (as.append bs)

instance : Append Forest := ⟨append⟩

@[simp] theorem nil_append (s : Forest) : nil ++ s = s := rfl
@[simp] theorem cons_append (x : Nat) (X a b : Forest) :
    cons x X a ++ b = cons x X (a ++ b) := rfl

@[simp] theorem append_nil (s : Forest) : s ++ nil = s := by
  induction s <;> simp_all

@[simp] theorem append_assoc (a b c : Forest) : (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a <;> simp_all

def one (x : Nat) (X : Forest) : Forest := .cons x X .nil

def roots : Forest → List Nat
  | .nil => []
  | .cons x _ as => x::as.roots

def labels : Forest → List Nat
  | .nil => []
  | .cons x X as => x::(X.labels++as.labels)

@[simp] theorem roots_append (a b : Forest) : (a++b).roots=a.roots++b.roots := by
  induction a <;> simp_all [roots]

@[simp] theorem labels_append (a b : Forest) : (a++b).labels=a.labels++b.labels := by
  induction a <;> simp_all [labels,List.append_assoc]

theorem root_mem {s : Forest} {x : Nat} (h : x∈s.roots) : x∈s.labels := by
  induction s with
  | nil => simp [roots] at h
  | cons y Y rest _ ih => simp only [roots,List.mem_cons] at h; simp [labels]; grind

def encode : Tree → Forest
  | .nil => .nil
  | .node x l r => encode l ++ one x (encode r)

/-- Reconstruct using an existing ordinary left subtree at the near end. -/
def build : Forest → Tree → Tree
  | .nil, a => a
  | .cons x X rest, a => build rest (.node x a (build X .nil))

def tree (s : Forest) : Tree := s.build .nil

@[simp] theorem build_append (a b : Forest) (t : Tree) :
    (a++b).build t = b.build (a.build t) := by
  induction a generalizing t <;> simp_all [build]

@[simp] theorem build_one (x : Nat) (X : Forest) (t : Tree) :
    (one x X).build t = .node x t X.tree := rfl

@[simp] theorem encode_build (s : Forest) (a : Tree) :
    encode (s.build a) = encode a ++ s := by
  induction s generalizing a with
  | nil => simp [build]
  | cons x X rest ih jh => simp [build,jh,encode,ih,one]

@[simp] theorem encode_tree (s : Forest) : encode s.tree=s := by simp [tree,encode]

@[simp] theorem tree_encode (t : Tree) : (encode t).tree=t := by
  induction t with
  | nil => rfl
  | node x l r ih jh => change ((encode l ++ one x (encode r)).build .nil)=_
                        rw [build_append,build_one]; change Tree.node x (encode l).tree (encode r).tree=_
                        rw [ih,jh]

@[simp] theorem encode_labels (t : Tree) : (encode t).labels=t.inorder := by
  induction t <;> simp_all [encode,one,labels,Tree.inorder]

@[simp] theorem tree_inorder (s : Forest) : s.tree.inorder=s.labels := by
  rw [←encode_labels,encode_tree]

def pairOff : Forest → Forest
  | .nil => .nil
  | .cons x X .nil => one x X
  | .cons x X (.cons y Y rest) => .cons x (X++one y Y) (pairOff rest)

def links : Forest → List (Nat × Nat)
  | .nil | .cons _ _ .nil => []
  | .cons x _ (.cons y _ rest) => (x,y)::rest.links

@[simp] theorem labels_pairOff (s : Forest) : s.pairOff.labels = s.labels := by
  induction s using pairOff.induct <;> simp_all [pairOff,labels,one,List.append_assoc]

theorem links_length (s : Forest) : s.links.length = s.roots.length / 2 := by
  induction s using pairOff.induct <;> simp_all [links,roots] <;> omega

def pop : Forest → Forest
  | .nil => .nil
  | .cons _ kids rest => kids ++ rest.pairOff

@[simp] theorem labels_pop (s : Nat) (kids rest : Forest) :
    (pop (.cons s kids rest)).labels=kids.labels++rest.labels := by simp [pop]

private def frames : Forest → List (Nat × Tree)
  | .nil => []
  | .cons k X rest => (k,X.tree)::frames rest

private theorem descend_build (s : Forest) (x : Nat) (a b : Tree) (acc : List (Nat × Tree)) :
    (s.build (.node x a b)).descend acc =
    (Tree.node x a b).descend (frames s ++ acc) := by
  induction s generalizing x a b acc with
  | nil => rfl
  | cons k K rest _ ih =>
    simp only [build,frames,List.cons_append]
    rw [ih,Tree.descend]; rfl

private theorem reassemble_frames (s : Forest) (a : Tree) :
    a.reassemble (frames s) = s.pairOff.build a := by
  induction s using pairOff.induct generalizing a <;>
    simp_all [frames,Tree.reassemble,pairOff,build,tree,one]

theorem tree_pop (s : Forest) : s.pop.tree = s.tree.pop := by
  cases s with
  | nil => simp [pop,tree,build,Tree.pop,Tree.descend,Tree.reassemble]
  | cons x X rest =>
    simp only [pop,tree,build_append]
    change rest.pairOff.build X.tree = ((rest.build (.node x .nil X.tree)).pop)
    simp [Tree.pop,descend_build,Tree.descend,reassemble_frames]

/-- A rotation at the global ordinary root removes just the farthest child. -/
theorem tree_shift (pre kids Y : Forest) (p y : Nat) :
    ((pre ++ one p kids) ++ one y Y).tree =
    (pre ++ one p (kids ++ one y Y)).tree.shift := by
  simp [tree,build_one,Tree.shift]

@[simp] theorem tree_push (x : Nat) (s : Forest) :
    (one x s).tree = .node x .nil s.tree := rfl

@[simp] theorem tree_pushMax (x : Nat) (s : Forest) :
    (s ++ one x .nil).tree = .node x s.tree .nil := by simp [tree,build]

end Forest
end DequeSplay
