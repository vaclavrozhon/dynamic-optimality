import Splay.CompilerNative

/-! Literal root-only simulation of disjoint matching moves on a right spine.
Temporary minimum keys are allocated in a finite interval below all live keys. -/
namespace DequeSplay.RightCompiler
open Tree

/-- An untouched suffix ends the matching. The other constructors leave the
next right-spine position alone or rotate the next two positions together. -/
inductive Matching where
  | done (tail : Tree)
  | single (v : Nat) (left : Tree) (rest : Matching)
  | pair (v : Nat) (leftV : Tree) (z : Nat) (leftZ : Tree) (rest : Matching)
  deriving Repr

namespace Matching
def before : Matching → Tree
  | .done t => t
  | .single v l s => .node v l s.before
  | .pair v l z h s => .node v l (.node z h s.before)

def after : Matching → Tree
  | .done t => t
  | .single v l s => .node v l s.after
  | .pair v l z h s => .node z (.node v l h) s.after

/-- Exactly this many distinct temporary names are needed. -/
def volume : Matching → Nat
  | .done _ => 0
  | .single _ _ s => s.volume+1
  | .pair _ _ _ _ s => s.volume+2

/-- Cost in ordinary binary-tree operations, preserving anchor root a and L. -/
def compile : Matching → Nat → Nat → List Op
  | .done _,_,_ => []
  | .single v _ s,base,a =>
    let d:=base+s.volume
    [.push d,.shift a,.shift v]++s.compile base v++[.pop d]
  | .pair v _ z _ s,base,a =>
    let e:=base+s.volume
    let d:=e+1
    [.push d,.shift a,.push e,.shift a,.shift v,.shift z,.pop e]++s.compile base z++[.pop d]

private theorem skip_begin (base a b : Nat) (A B R : Tree)
    (fresh : Above (base+1) (.node a A (.node b B R))) :
    NativeRun (.node a A (.node b B R)) [.push base,.shift a,.shift b]
      (.node b (.node a (.node base .nil A) B) R) :=
  .cons (.push fresh) (.cons (.shift ..) (.cons (.shift ..) (.nil _)))

private theorem pop2 (d a b : Nat) (A B R : Tree) :
    NativeStep (.node b (.node a (.node d .nil A) B) R) (.pop d) (.node a A (.node b B R)) := by
  have h:=NativeStep.pop (x:=d) (t:=.node b (.node a (.node d .nil A) B) R) (by simp [Tree.minKey])
  simpa [Tree.pop,Tree.descend,Tree.reassemble] using h

private theorem pop3 (d a b z : Nat) (A B C R : Tree) :
    NativeStep (.node z (.node b (.node a (.node d .nil A) B) C) R) (.pop d)
      (.node z (.node a A (.node b B C)) R) := by
  have h:=NativeStep.pop (x:=d) (t:=.node z (.node b (.node a (.node d .nil A) B) C) R) (by simp [Tree.minKey])
  simpa [Tree.pop,Tree.descend,Tree.reassemble] using h

private theorem pair_begin (e a v z : Nat) (A B C R : Tree)
    (fresh : Above (e+2) (.node a A (.node v B (.node z C R)))) :
    NativeRun (.node a A (.node v B (.node z C R)))
      [.push (e+1),.shift a,.push e,.shift a,.shift v,.shift z,.pop e]
      (.node z (.node a (.node (e+1) .nil A) (.node v B C)) R) := by
  have lo : Above (e+1) (.node a (.node (e+1) .nil A) (.node v B (.node z C R))) := by
    obtain ⟨ax,la,tail⟩:=above_node_iff.mp fresh
    exact above_node_iff.mpr ⟨by omega,above_node_iff.mpr ⟨Nat.le_refl _,above_nil _,la.lower (by omega)⟩,
      tail.lower (by omega)⟩
  exact .cons (.push fresh) (.cons (.shift ..) (.cons (.push lo) (.cons (.shift ..)
    (.cons (.shift ..) (.cons (.shift ..) ((pop3 ..).singleton))))))

theorem compiled (s : Matching) (base a : Nat) (A : Tree)
    (fresh : Above (base+s.volume) (.node a A s.before)) :
    NativeRun (.node a A s.before) (s.compile base a) (.node a A s.after) := by
  induction s generalizing a A with
  | done R => exact .nil _
  | single v B s ih =>
    let d:=base+s.volume
    change Above (d+1) (.node a A (.node v B s.before)) at fresh
    have begin:=skip_begin d a v A B s.before fresh
    obtain ⟨_,_,tail⟩:=above_node_iff.mp fresh
    obtain ⟨vok,Bok,Rok⟩:=above_node_iff.mp tail
    obtain ⟨aok,Aok,_⟩:=above_node_iff.mp fresh
    have below : Above d (.node v (.node a (.node d .nil A) B) s.before) := by
      exact above_node_iff.mpr ⟨by omega,above_node_iff.mpr ⟨by omega,
        above_node_iff.mpr ⟨Nat.le_refl _,above_nil _,Aok.lower (by omega)⟩,Bok.lower (by omega)⟩,Rok.lower (by omega)⟩
    exact (begin.append (ih v _ below)).append (pop2 d a v A B s.after).singleton
  | pair v B z C s ih =>
    let e:=base+s.volume
    let d:=e+1
    change Above (e+2) (.node a A (.node v B (.node z C s.before))) at fresh
    have begin:=pair_begin e a v z A B C s.before fresh
    obtain ⟨ax,aa,t⟩:=above_node_iff.mp fresh
    obtain ⟨vx,vb,t'⟩:=above_node_iff.mp t
    obtain ⟨zx,zc,tr⟩:=above_node_iff.mp t'
    have below : Above e (.node z (.node a (.node d .nil A) (.node v B C)) s.before) := by
      exact above_node_iff.mpr ⟨by omega,above_node_iff.mpr ⟨by omega,
        above_node_iff.mpr ⟨by dsimp [d];omega,above_nil _,aa.lower (by omega)⟩,
        above_node_iff.mpr ⟨by omega,vb.lower (by omega),zc.lower (by omega)⟩⟩,tr.lower (by omega)⟩
    exact (begin.append (ih z _ below)).append (pop2 d a z A (.node v B C) s.after).singleton

theorem length_compile (s : Matching) (base a : Nat) :
    (s.compile base a).length=4*s.volume := by
  induction s generalizing a with
  | done => rfl
  | single v B s ih => simp [compile,volume,ih,Nat.mul_add]
  | pair v B z C s ih => simp [compile,volume,ih,Nat.mul_add]

/-- If the far matching includes the root edge, perform that root rotation
first, then apply the anchor-preserving code to the disjoint suffix. -/
theorem root_pair (s : Matching) (base a b : Nat) (A B : Tree)
    (fresh : Above (base+s.volume) (.node a A (.node b B s.before))) :
    NativeRun (.node a A (.node b B s.before)) (.shift b::s.compile base b)
      (.node b (.node a A B) s.after) := by
  obtain ⟨ax,aa,t⟩:=above_node_iff.mp fresh
  obtain ⟨bx,bb,rr⟩:=above_node_iff.mp t
  exact .cons (.shift ..) (s.compiled base b _ (above_node_iff.mpr ⟨bx,above_node_iff.mpr ⟨ax,aa,bb⟩,rr⟩))

end Matching

/- A sheltered future maximum below an arbitrary right-spine prefix.
The list records all strictly intermediate vertices and their left subtrees. -/
namespace Sheltered
def chain : List (Nat×Tree) → Tree → Tree
  | [],t => t
  | (v,B)::xs,t => .node v B (chain xs t)

def compile : List (Nat×Tree) → Nat → Nat → Nat → List Op
  | [],_,_,z => [.shift z]
  | (b,_)::xs,base,a,z =>
    let d:=base+xs.length
    [.push d,.shift a,.shift b]++compile xs base b z++[.pop d]

theorem compiled (xs : List (Nat×Tree)) (base a z : Nat) (A Z R : Tree)
    (fresh : Above (base+xs.length) (.node a A (chain xs (.node z Z R)))) :
    NativeRun (.node a A (chain xs (.node z Z R))) (compile xs base a z)
      (.node z (.node a A (chain xs Z)) R) := by
  induction xs generalizing a A with
  | nil => exact (NativeStep.shift ..).singleton
  | cons bB xs ih =>
    obtain ⟨b,B⟩:=bB
    let d:=base+xs.length
    change Above (d+1) (.node a A (.node b B (chain xs (.node z Z R)))) at fresh
    have begin:=Matching.skip_begin d a b A B (chain xs (.node z Z R)) fresh
    obtain ⟨ax,aa,t⟩:=above_node_iff.mp fresh
    obtain ⟨bx,bb,rr⟩:=above_node_iff.mp t
    have cap : Above d (.node b (.node a (.node d .nil A) B) (chain xs (.node z Z R))) := by
      exact above_node_iff.mpr ⟨by omega,above_node_iff.mpr ⟨by omega,
        above_node_iff.mpr ⟨Nat.le_refl _,above_nil _,aa.lower (by omega)⟩,bb.lower (by omega)⟩,rr.lower (by omega)⟩
    exact (begin.append (ih b _ cap)).append (Matching.pop3 d a b z A B (chain xs Z) R).singleton

theorem length_compile (xs : List (Nat×Tree)) (base a z : Nat) :
    (compile xs base a z).length=4*xs.length+1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons head xs ih => obtain ⟨v,B⟩:=head;simp [compile,ih,Nat.mul_succ]

end Sheltered
end DequeSplay.RightCompiler
