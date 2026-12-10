import Splay.PathCutDefs
import Splay.RelaxedCompiler

/-! The opposite fixed arm of an ordinary path search has a literal
matching on an initial segment of its right spine. A group crossing
the cut preserves the upper-arm state and ends this matching. -/
namespace DequeSplay.Relaxed.NearMatch
open StaticPath RightCompiler
private theorem nodeFacts {a : Nat} {l r : Tree} (h : (Tree.node a l r).Ordered) :
    l.Ordered ∧ r.Ordered ∧ ∀x∈l.inorder,x<a := by
  have all := List.pairwise_append.mp h
  exact ⟨all.1,(List.pairwise_cons.mp all.2.1).2,fun x mem=>all.2.2 x mem _ List.mem_cons_self⟩

def farPairs (cut : Nat) : NearMatch→Nat
  | .source ..=>0
  | .single _ _ m=>farPairs cut m
  | .pair b _ a _ m=>farPairs cut m + if cut<a ∧ cut<b then 1 else 0

def farMatch (cut : Nat) (f : Nat→Nat) : NearMatch→Matching
  | .source _ tail=>.done (aboveFlip cut f tail)
  | .single x X m=>
    if x≤cut then .done (aboveFlip cut f X) else
      .single (f x) (aboveFlip cut f X) (farMatch cut f m)
  | .pair y Y x X m=>
    if y≤cut then .done (aboveFlip cut f Y) else
      if x≤cut then .done (.node (f y) (aboveFlip cut f Y) (aboveFlip cut f X)) else
        .pair (f y) (aboveFlip cut f Y) (f x) (aboveFlip cut f X) (farMatch cut f m)

private theorem farPairs_zero (cut : Nat) (m : NearMatch)
    (small : ∀x∈m.before.inorder,x≤cut) : farPairs cut m=0 := by
  induction m with
  | source => rfl
  | single a A m ih=>exact ih (fun x hx=>small _ (List.mem_append_left _ hx))
  | pair b B a A m ih=>
    have cap : b≤cut := small _ (List.mem_append_right _ List.mem_cons_self)
    have low := ih (fun x hx=>small _ (List.mem_append_left _ (List.mem_append_left _ hx)))
    simp [farPairs,low,show ¬cut<b by omega]

/-- Each upper-upper group rotates once, and every explicit single in the
matched prefix comes from an actual earlier single in the full row. -/
theorem far_spec (cut : Nat) (f : Nat→Nat) (m : NearMatch)
    (lo : m.sourceName≤cut) (ord : m.before.Ordered) :
    (farMatch cut f m).before=aboveFlip cut f m.before ∧
    (farMatch cut f m).after=aboveFlip cut f m.after ∧
    (farMatch cut f m).pairs=farPairs cut m ∧
    (farMatch cut f m).volume≤2*(farMatch cut f m).pairs+m.singles := by
  induction m with
  | source x tail=>
    change x≤cut at lo
    simp [farMatch,farPairs,Matching.pairs,Matching.before,Matching.after,Matching.volume,before,after,singles,aboveFlip,lo]
  | single a A m ih=>
    obtain ⟨s,_,left⟩:=nodeFacts ord
    obtain ⟨b,e,p,v⟩:=ih lo s
    by_cases low : a≤cut
    · have zero:=farPairs_zero cut m (fun x hx=>Nat.le_trans (Nat.le_of_lt (left x hx)) low)
      simp [farMatch,low,before,after,farPairs,aboveFlip,Matching.before,Matching.after,Matching.pairs,Matching.volume,zero]
    · simp [farMatch,low,before,after,farPairs,singles,aboveFlip,Matching.before,Matching.after,Matching.pairs,Matching.volume,b,e,p] at *
      omega
  | pair b B a A m ih=>
    obtain ⟨someOrd,_,bl⟩:=nodeFacts ord
    obtain ⟨mo,_,al⟩:=nodeFacts someOrd
    have ab : a<b := bl _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨bfr,aft,p,v⟩:=ih lo mo
    by_cases lowB : b≤cut
    · have lowA : a≤cut := by omega
      have zero:=farPairs_zero cut m (fun x hx=>Nat.le_trans (Nat.le_of_lt (al x hx)) lowA)
      simp [farMatch,farPairs,lowB,lowA,show ¬cut<b by omega,aboveFlip,before,after,singles,
        Matching.before,Matching.after,Matching.pairs,Matching.volume,zero]
    · by_cases lowA : a≤cut
      · have zero:=farPairs_zero cut m (fun x hx=>Nat.le_trans (Nat.le_of_lt (al x hx)) lowA)
        simp [farMatch,farPairs,lowB,lowA,show ¬cut<a by omega,aboveFlip,before,after,singles,
          Matching.before,Matching.after,Matching.pairs,Matching.volume,zero]
      · simp [farMatch,farPairs,lowB,lowA,show cut<a by omega,show cut<b by omega,aboveFlip,before,after,singles,
          Matching.before,Matching.after,Matching.pairs,Matching.volume,bfr,aft,p] at *
        omega

end DequeSplay.Relaxed.NearMatch

namespace DequeSplay.StaticPath
open Relaxed RightCompiler RootPreparation

theorem far_row (m : NearMatch) (cut : Nat) (f : Nat→Nat) (q : Nat)
    (lo : m.sourceName≤cut) (sorted : m.before.Ordered) (cap : m.singles≤q) :
    Relaxed.Row q (aboveFlip cut f m.before) (aboveFlip cut f m.after) 0 := by
  obtain ⟨b,e,_,v⟩:=m.far_spec cut f lo sorted
  rw [←b,←e]
  cases eq : m.farMatch cut f with
  | done t=>exact .quiet _
  | single a A tail=>exact .matchTail a A tail (by rw [eq] at v; simp [Matching.volume,Matching.pairs] at v;omega)
  | pair a A b B tail=>exact .matchRoot a b A B tail (by rw [eq] at v; simp [Matching.volume,Matching.pairs] at v;omega)

theorem far_drops (m : NearMatch) (cut : Nat) (f : Nat→Nat) (lo : m.sourceName≤cut)
    (sorted : m.before.Ordered) :
    rightDepth (aboveFlip cut f m.after)+m.farPairs cut=rightDepth (aboveFlip cut f m.before) := by
  obtain ⟨b,e,p,_⟩:=m.far_spec cut f lo sorted
  rw [←b,←e,←p]
  exact Matching.drops _

end DequeSplay.StaticPath
