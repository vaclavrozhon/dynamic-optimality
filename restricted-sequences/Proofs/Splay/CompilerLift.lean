import Splay.CompilerCost

namespace DequeSplay
open Forest Tree
namespace RightCompiler

def raised (pad : Nat) : Tree→Tree
  | .nil => .nil
  | .node v l r => .node (pad+v) (raised pad l) (raised pad r)

@[simp] theorem inorder_raised (p : Nat) (t : Tree) :
    (raised p t).inorder=t.inorder.map (p+·) := by
  induction t <;> simp_all [raised,inorder]

@[simp] theorem encode_raised (p : Nat) (t : Tree) :
    Forest.encode (raised p t)=(Forest.encode t).rename (p+·) := by
  induction t <;> simp_all [raised,encode,Forest.rename,one]

theorem above_raised (pad : Nat) (t : Tree) : Tree.Above pad (raised pad t) := by
  intro x m
  obtain ⟨y,_,rfl⟩:=List.mem_map.mp ((inorder_raised pad t) ▸ m)
  omega

@[simp] theorem min_raised (p : Nat) (t : Tree) : (raised p t).minKey=(t.minKey).map (p+·) := by
  simp [Tree.minKey_inorder,List.head?_map]

theorem pop_raised (p : Nat) (t : Tree) : (raised p t).pop=raised p t.pop := by
  have eqpop (s : Forest) : (s.rename (p+·)).pop=s.pop.rename (p+·) := by
    cases s <;> simp [Forest.pop,Forest.rename]
  have recover (s : Tree) : (Forest.encode s).pop=Forest.encode s.pop := by
    simpa using congrArg Forest.encode (tree_pop (Forest.encode s))
  have h : Forest.encode (raised p t).pop = Forest.encode (raised p t.pop) := by
    rw [←recover,encode_raised,eqpop,recover,encode_raised]
  simpa only [tree_encode] using congrArg Forest.tree h

theorem same_pop_pairs (pad : Nat) (t : Tree) (x : Nat) :
    Op.nativePairs (raised pad t) (.pop (pad+x))=Op.nativePairs t (.pop x) := by
  simp only [Op.nativePairs,encode_raised]
  cases Forest.encode t <;> simp [Forest.rename]

namespace Matching

def raise (p : Nat) : Matching→Matching
  | .done t => .done (raised p t)
  | .single v l m => .single (p+v) (raised p l) (m.raise p)
  | .pair v l z b m => .pair (p+v) (raised p l) (p+z) (raised p b) (m.raise p)

@[simp] theorem before_raise (p : Nat) (m : Matching) : (m.raise p).before=raised p m.before := by
  induction m <;> simp_all [raise,before,raised]

@[simp] theorem after_raise (p : Nat) (m : Matching) : (m.raise p).after=raised p m.after := by
  induction m <;> simp_all [raise,after,raised]

@[simp] theorem volume_raise (p : Nat) (m : Matching) : (m.raise p).volume=m.volume := by
  induction m <;> simp_all [raise,volume]
end Matching

namespace Sheltered
def raiseFrame (p : Nat) (x : Nat×Tree) : Nat×Tree := (p+x.1,raised p x.2)

@[simp] theorem chain_raise (p : Nat) (s : List (Nat×Tree)) (t : Tree) :
    chain (s.map (raiseFrame p)) (raised p t)=raised p (chain s t) := by
  induction s with
  | nil => rfl
  | cons x s ih => obtain ⟨v,l⟩:=x; simp [chain,raiseFrame,raised,ih]
end Sheltered
end RightCompiler
end DequeSplay
