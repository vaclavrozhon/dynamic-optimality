import SplayLaminar.CappedHolder
import Splay.RelaxedNear

/-! Exact lower-ancestor edge changes on a clipped own source and on a passive
minimum splice.  The released old children of the source have priority over
the surviving minimum-path roots. -/
namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayLaminar.Arm.Capped

def rootEdges (p : Option Nat) : Tree → Multiset Edge
  | .nil => 0
  | .node x l _ => {(x,p)} + rootEdges p l

theorem rebase (p q : Option Nat) (t : Tree) :
    holders p t + rootEdges q t = holders q t + rootEdges p t := by
  induction t with
  | nil => rfl
  | node x l r il ir =>
    simp only [holders,rootEdges]
    calc
      _ = (holders p l + rootEdges q l) + ({(x,p)}+{(x,q)}+holders (some x) r) := by ac_rfl
      _ = _ := by rw [il]; ac_rfl

def sourceTail : NearMatch → Tree
  | .source _ r => r
  | .single _ _ m | .pair _ _ _ _ m => sourceTail m

def released (m : NearMatch) (p : Option Nat) := rootEdges p (sourceTail m)

def captured : NearMatch → Multiset Edge
  | .source .. => 0
  | .single _ _ m => captured m
  | .pair b _ a _ m => {(b,some a)} + captured m

def priorCapture (p : Option Nat) : NearMatch → Multiset Edge
  | .source .. => 0
  | .single _ _ m => priorCapture p m
  | .pair b _ _ _ m => {(b,p)} + priorCapture p m

theorem near_replace (m : NearMatch) (p : Option Nat) :
    holders p m.before + released m p + captured m =
      holders p m.after + {(m.sourceName,p)} + released m (some m.sourceName) + priorCapture p m := by
  induction m with
  | source x r =>
    simp only [NearMatch.before,NearMatch.after,NearMatch.sourceName,holders,released,
      sourceTail,captured,priorCapture,zero_add,add_zero]
    have t:=rebase (some x) p r
    calc
      _ = {(x,p)} + (holders (some x) r + rootEdges p r) := by ac_rfl
      _ = _ := by rw [t];ac_rfl
  | single a A m ih =>
    simp only [NearMatch.before,NearMatch.after,NearMatch.sourceName,holders,released,
      sourceTail,captured,priorCapture] at ih ⊢
    calc
      _ = (holders p m.before + rootEdges p (sourceTail m) + captured m) +
              ({(a,p)}+holders (some a) A) := by ac_rfl
      _ = _ := by rw [ih];ac_rfl
  | pair b B a A m ih =>
    simp only [NearMatch.before,NearMatch.after,NearMatch.sourceName,holders,released,
      sourceTail,captured,priorCapture] at ih ⊢
    calc
      _ = (holders p m.before + rootEdges p (sourceTail m) + captured m) +
              ({(a,p)}+{(b,p)}+{(b,some a)}+holders (some a) A+holders (some b) B) := by ac_rfl
      _ = _ := by rw [ih];ac_rfl

theorem passive_captures (m : NearMatch) (zero : m.pairs=0) :
    captured m=0 ∧ ∀p,priorCapture p m=0 := by
  induction m with
  | source x r => exact ⟨rfl,fun _=>rfl⟩
  | single a A m ih => exact ih zero
  | pair b B a A m ih => simp [NearMatch.pairs] at zero

theorem passive_replace (m : NearMatch) (zero : m.pairs=0) (p : Option Nat) :
    holders p m.before + released m p =
      holders p m.after + {(m.sourceName,p)} + released m (some m.sourceName) := by
  obtain ⟨c,a⟩:=passive_captures m zero
  simpa [c,a] using near_replace m p

#print axioms near_replace
#print axioms passive_replace
end SplayLaminar.Packet
