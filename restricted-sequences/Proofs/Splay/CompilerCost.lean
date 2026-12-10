import Splay.NativeInventory
import Splay.RootPreparation
import Splay.RightCompiler

/-! Pair-cost and population accounting for the literal tree gadgets.
In particular all intermediate root shifts are ordinary tree operations. -/
namespace DequeSplay
open Tree

def Op.nativePairs (t : Tree) (op : Op) :=
  match op,Forest.encode t with
  | .pop _,.cons _ _ rest => rest.links.length
  | _,_ => 0

def nativeCost (t : Tree) : List Op → Nat
  | [] => 0
  | op::w => op.nativePairs t + nativeCost (t.applyOp op) w

theorem NativeRun.cost_append {t u : Tree} {w : List Op}
    (h : NativeRun t w u) (q : List Op) :
    nativeCost t (w++q)=nativeCost t w+nativeCost u q := by
  induction h with
  | nil => simp [nativeCost]
  | cons step _ ih => simp [nativeCost,step.eval,ih,Nat.add_assoc]

namespace RightCompiler
open RootPreparation

private theorem descend_acc (t : Tree) (q : List (Nat×Tree)):
    t.descend q=((t.descend []).1,(t.descend []).2++q) := by
  induction t generalizing q with
  | nil => simp [Tree.descend]
  | node x l r ih _ =>
    cases l with
    | nil => simp [Tree.descend]
    | node a A B =>
      simp only [Tree.descend]
      rw [ih ((x,r)::q),ih [(x,r)]]
      simp

private theorem reassemble_depth (c : Tree) (q : List (Nat×Tree)) (x : Nat) (r : Tree) :
    rightDepth (c.reassemble (q++[(x,r)]))≤rightDepth r+2 := by
  match q with
  | [] => simp [Tree.reassemble,rightDepth]
  | [(a,A)] => simp [Tree.reassemble,rightDepth]
  | (a,A)::(b,B)::rest =>
    simpa [Tree.reassemble] using reassemble_depth (.node a c (.node b A B)) rest x r

theorem pop_depth (t : Tree) : rightDepth t.pop≤rightDepth t+1 := by
  cases t with
  | nil => simp [Tree.pop,Tree.descend,Tree.reassemble,rightDepth]
  | node x l r =>
    cases l with
    | nil => simp [Tree.pop,Tree.descend,Tree.reassemble,rightDepth];omega
    | node a A B =>
      simp only [Tree.pop,Tree.descend,rightDepth]
      rw [descend_acc]
      exact reassemble_depth _ _ _ _

namespace Matching
def pairs : Matching → Nat
  | .done _ => 0
  | .single _ _ m => m.pairs
  | .pair _ _ _ _ m => m.pairs+1

theorem drops (m : Matching) : rightDepth m.after + m.pairs=rightDepth m.before := by
  induction m with
  | done => simp [before,after,pairs]
  | single v B m ih => simp [before,after,pairs,rightDepth];omega
  | pair v B z C m ih => simp [before,after,pairs,rightDepth];omega

end Matching

namespace Sheltered

theorem depth_chain (s : List (Nat×Tree)) (t : Tree) :
    rightDepth (chain s t)=s.length+rightDepth t := by
  induction s with
  | nil => simp [chain]
  | cons b s ih => obtain ⟨v,B⟩:=b;simp [chain,rightDepth,ih];omega

theorem drops (xs : List (Nat×Tree)) (a z : Nat) (A Z R : Tree) :
    rightDepth (.node z (.node a A (chain xs Z)) R)+(xs.length+1)=
      rightDepth (.node a A (chain xs (.node z Z R))) := by
  simp [rightDepth,depth_chain];omega

end Sheltered
end RightCompiler
end DequeSplay
