import SplayLaminar.ArmCompiler
import Mathlib.Tactic

/-! Restrict an ordinary external-leaf BST to a fixed set of marked gaps.
The maximum leaf in the left operand names each binary branch. -/
namespace SplayLaminar.GapProjection
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.RightCompiler

structure Piece where
  tree : Tree
  last : Nat
  deriving Repr, DecidableEq

def join (p q : Piece) : Piece := ⟨.node p.last p.tree q.tree,q.last⟩

def glue : Option Piece → Option Piece → Option Piece
  | none, q => q
  | p, none => p
  | some p, some q => some (join p q)

def cut (Z : Finset Nat) (cap : Nat) : Tree → Option Piece
  | .nil => if cap∈Z then some ⟨.nil,cap⟩ else none
  | .node x l r => glue (cut Z x l) (cut Z cap r)

def leaves : Option Piece → List Nat
  | none => []
  | some p => p.tree.inorder++[p.last]

@[simp] theorem leaves_glue (p q : Option Piece) :
    leaves (glue p q)=leaves p++leaves q := by
  cases p <;> cases q <;> simp [glue,leaves,join,inorder,List.append_assoc]

theorem leaves_cut (Z : Finset Nat) (cap : Nat) (t : Tree) :
    leaves (cut Z cap t) = (t.inorder++[cap]).filter (fun x => decide (x∈Z)) := by
  induction t generalizing cap with
  | nil => by_cases h:cap∈Z <;> simp [cut,leaves,inorder,h]
  | node x l r il ir =>
    rw [cut,leaves_glue,il,ir]
    by_cases yes:x∈Z <;> simp [inorder,List.filter_append,List.append_assoc,List.filter_cons,yes]

theorem has_cap (Z : Finset Nat) {cap : Nat} (inside : cap∈Z) (t : Tree) :
    ∃p,cut Z cap t=some p := by
  cases k:cut Z cap t with
  | some p => exact ⟨p,rfl⟩
  | none =>
    have no:=leaves_cut Z cap t
    simp [k,leaves,List.filter_append,inside] at no

theorem ordered {Z : Finset Nat} {cap : Nat} {t : Tree} {p : Piece}
    (h : (t.inorder++[cap]).Pairwise (·<·)) (eq : cut Z cap t=some p) :
    p.tree.Ordered := by
  have r:=leaves_cut Z cap t
  rw [eq] at r
  change p.tree.inorder++[p.last]=_ at r
  have c: (p.tree.inorder++[p.last]).Pairwise (·<·) := by rw [r]; exact h.filter _
  exact (List.pairwise_append.1 c).1

def count (p : Option Piece) : Nat := if p.isSome then 1 else 0

def paired (p q : Option Piece) : Nat := if p.isSome && q.isSome then 1 else 0

def single (p q : Option Piece) : Nat := if p.isSome != q.isSome then 1 else 0

def nearBase (Z : Finset Nat) (cap : Nat) : NearMatch → Option Piece
  | .source _ r => cut Z cap r
  | .single a _ m | .pair _ _ a _ m => nearBase Z a m

def nearPairs (Z : Finset Nat) (cap : Nat) : NearMatch → Nat
  | .source .. => 0
  | .single a _ m => nearPairs Z a m
  | .pair b B a A m => nearPairs Z a m + paired (cut Z b A) (cut Z cap B)

def nearSingles (Z : Finset Nat) (cap : Nat) : NearMatch → Nat
  | .source .. => 0
  | .single a A m => nearSingles Z a m + count (cut Z cap A)
  | .pair b B a A m => nearSingles Z a m + single (cut Z b A) (cut Z cap B)

structure NearRestriction (Z : Finset Nat) (cap : Nat) (m : NearMatch) where
  shadow : NearMatch
  last : Nat
  pre : cut Z cap m.before = some ⟨shadow.before,last⟩
  post : cut Z cap m.after = some ⟨shadow.after,last⟩
  source : shadow.sourceName=m.sourceName
  pairs : shadow.pairs=nearPairs Z cap m
  singles : shadow.singles=nearSingles Z cap m

set_option maxHeartbeats 800000 in
theorem restrict_near (Z : Finset Nat) (m : NearMatch) (cap : Nat)
    (mark : m.sourceName∈Z) (base : (nearBase Z cap m).isSome=true) :
    Nonempty (NearRestriction Z cap m) := by
  induction m generalizing cap with
  | source x r =>
    change x∈Z at mark
    cases k:cut Z cap r with
    | none => simp [nearBase,k] at base
    | some p =>
      refine ⟨.mk (.source x p.tree) p.last ?_ ?_ rfl rfl rfl⟩
      · simp [NearMatch.before,cut,glue,join,mark,k]
      · simpa [NearMatch.after] using k
  | single a A m ih =>
    obtain ⟨r⟩:=ih a mark base
    cases k:cut Z cap A with
    | none =>
      refine ⟨.mk r.shadow r.last ?_ ?_ r.source r.pairs ?_⟩
      · simp [NearMatch.before,cut,k,r.pre,glue]
      · simp [NearMatch.after,cut,k,r.post,glue]
      · simpa [nearSingles,k,count] using r.singles
    | some P =>
      refine ⟨.mk (.single r.last P.tree r.shadow) P.last ?_ ?_ r.source r.pairs ?_⟩
      · simp [NearMatch.before,cut,k,r.pre,glue,join]
      · simp [NearMatch.after,cut,k,r.post,glue,join]
      · simp [NearMatch.singles,nearSingles,k,count,r.singles]
  | pair b B a A m ih =>
    obtain ⟨r⟩:=ih a mark base
    cases k:cut Z b A <;> cases j:cut Z cap B
    case none.none =>
      refine ⟨.mk r.shadow r.last ?_ ?_ r.source ?_ ?_⟩
      · simp [NearMatch.before,cut,k,j,r.pre,glue]
      · simp [NearMatch.after,cut,k,j,r.post,glue]
      · simp [nearPairs,k,j,paired,r.pairs]
      · simp [nearSingles,k,j,single,r.singles]
    case none.some Q =>
      refine ⟨.mk (.single r.last Q.tree r.shadow) Q.last ?_ ?_ r.source ?_ ?_⟩
      · simp [NearMatch.before,cut,k,j,r.pre,glue,join]
      · simp [NearMatch.after,cut,k,j,r.post,glue,join]
      · simp [NearMatch.pairs,nearPairs,k,j,paired,r.pairs]
      · simp [NearMatch.singles,nearSingles,k,j,single,r.singles]
    case some.none P =>
      refine ⟨.mk (.single r.last P.tree r.shadow) P.last ?_ ?_ r.source ?_ ?_⟩
      · simp [NearMatch.before,cut,k,j,r.pre,glue,join]
      · simp [NearMatch.after,cut,k,j,r.post,glue,join]
      · simp [NearMatch.pairs,nearPairs,k,j,paired,r.pairs]
      · simp [NearMatch.singles,nearSingles,k,j,single,r.singles]
    case some.some P Q =>
      refine ⟨.mk (.pair P.last Q.tree r.last P.tree r.shadow) Q.last ?_ ?_ r.source ?_ ?_⟩
      · simp [NearMatch.before,cut,k,j,r.pre,glue,join]
      · simp [NearMatch.after,cut,k,j,r.post,glue,join]
      · simp [NearMatch.pairs,nearPairs,k,j,paired,r.pairs]
      · simp [NearMatch.singles,nearSingles,k,j,single,r.singles]

def farCost (Z : Finset Nat) : Matching → Nat
  | .done _ => 0
  | .single a A m => farCost Z m + count (cut Z a A)
  | .pair a A b B m => farCost Z m + count (cut Z a A) + count (cut Z b B)

structure FarRestriction (Z : Finset Nat) (cap : Nat) (m : Matching) where
  shadow : Matching
  last : Nat
  pre :cut Z cap m.before=some ⟨shadow.before,last⟩
  post :cut Z cap m.after=some ⟨shadow.after,last⟩
  cost :shadow.volume=farCost Z m

set_option maxHeartbeats 800000 in
theorem restrict_far (Z : Finset Nat) (cap : Nat) (mark : cap∈Z) (m : Matching) :
    Nonempty (FarRestriction Z cap m) := by
  induction m with
  | done t =>
    obtain ⟨p,hp⟩:=has_cap Z mark t
    exact ⟨.mk (.done p.tree) p.last hp hp rfl⟩
  | single a A m ih =>
    obtain ⟨r⟩:=ih
    cases k:cut Z a A with
    | none =>
      refine ⟨.mk r.shadow r.last ?_ ?_ ?_⟩
      · simp [Matching.before,cut,k,r.pre,glue]
      · simp [Matching.after,cut,k,r.post,glue]
      · simp [farCost,k,count,r.cost]
    | some P =>
      refine ⟨.mk (.single P.last P.tree r.shadow) r.last ?_ ?_ ?_⟩
      · simp [Matching.before,cut,k,r.pre,glue,join]
      · simp [Matching.after,cut,k,r.post,glue,join]
      · simp [Matching.volume,farCost,k,count,r.cost]
  | pair a A b B m ih =>
    obtain ⟨r⟩:=ih
    cases k:cut Z a A <;> cases j:cut Z b B
    case none.none =>
      refine ⟨.mk r.shadow r.last ?_ ?_ ?_⟩
      · simp [Matching.before,cut,k,j,r.pre,glue]
      · simp [Matching.after,cut,k,j,r.post,glue]
      · simp [farCost,k,j,count,r.cost]
    case none.some Q =>
      refine ⟨.mk (.single Q.last Q.tree r.shadow) r.last ?_ ?_ ?_⟩
      · simp [Matching.before,cut,k,j,r.pre,glue,join]
      · simp [Matching.after,cut,k,j,r.post,glue,join]
      · simp [Matching.volume,farCost,k,j,count,r.cost]
    case some.none P =>
      refine ⟨.mk (.single P.last P.tree r.shadow) r.last ?_ ?_ ?_⟩
      · simp [Matching.before,cut,k,j,r.pre,glue,join]
      · simp [Matching.after,cut,k,j,r.post,glue,join]
      · simp [Matching.volume,farCost,k,j,count,r.cost]
    case some.some P Q =>
      refine ⟨.mk (.pair P.last P.tree Q.last Q.tree r.shadow) r.last ?_ ?_ ?_⟩
      · simp [Matching.before,cut,k,j,r.pre,glue,join]
      · simp [Matching.after,cut,k,j,r.post,glue,join]
      · simp [Matching.volume,farCost,k,j,count,r.cost,Nat.add_assoc]

#print axioms restrict_near
#print axioms restrict_far
end SplayLaminar.GapProjection
