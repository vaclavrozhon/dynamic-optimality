import Splay.PathFarCut

/-! Restrict an actual near matching at a fixed spatial cut. A mixed double group
is the only operation that can create a new singleton across that cut. -/
namespace DequeSplay.Relaxed.NearMatch
open StaticPath

def nearCut (cut : Nat) : NearMatch→NearMatch
  | .source x R => .source x (below cut R)
  | .single a A m => if a≤cut then .single a (below cut A) (nearCut cut m) else nearCut cut m
  | .pair b B a A m => if b≤cut then .pair b (below cut B) a (below cut A) (nearCut cut m)
      else if a≤cut then .single a (below cut A) (nearCut cut m) else nearCut cut m

def mixed (cut : Nat) : NearMatch→Nat
  | .source .. => 0
  | .single _ _ m => mixed cut m
  | .pair b _ a _ m => (if a≤cut ∧ cut<b then 1 else 0)+mixed cut m

private theorem inside {v : Nat} {l r : Tree} (sort : (Tree.node v l r).Ordered) :
    l.Ordered ∧ (∀k∈l.inorder,k<v) := by
  have pr:=List.pairwise_append.mp sort
  exact ⟨pr.1, fun k mem=>pr.2.2 k mem v (by simp)⟩

@[simp] theorem near_source (cut : Nat) (m : NearMatch) : (nearCut cut m).sourceName=m.sourceName := by
  induction m with
  | source => rfl
  | single k r m ih => by_cases h:k≤cut <;> simp [nearCut,h,sourceName,ih]
  | pair b B a A m ih => by_cases hb:b≤cut <;> by_cases ha:a≤cut <;> simp [nearCut,hb,ha,sourceName,ih]

theorem near_shapes (cut : Nat) (m : NearMatch) (low : m.sourceName≤cut) (sort : m.before.Ordered) :
    (nearCut cut m).before=below cut m.before ∧ (nearCut cut m).after=below cut m.after := by
  induction m with
  | source x R => simp [nearCut,before,after,below,show x≤cut from low]
  | single a A m ih =>
    obtain ⟨l,r⟩:= ih low (inside sort).1
    by_cases ha:a≤cut <;> simp [nearCut,ha,before,after,below,l,r]
  | pair b B a A m ih =>
    have inner:=(inside sort).1
    have ab : a<b := (inside sort).2 _ (by simp [Tree.inorder])
    obtain ⟨l,r⟩:=ih low (inside inner).1
    by_cases hb:b≤cut
    · have ha:a≤cut:=by omega
      simp [nearCut,hb,ha,before,after,below,l,r]
    · by_cases ha:a≤cut <;> simp [nearCut,hb,ha,before,after,below,l,r]

private theorem zero_mixed (cut : Nat) (m : NearMatch) (bound : ∀k∈m.before.inorder,k≤cut) :
    mixed cut m=0 := by
  induction m with
  | source => rfl
  | single a A m ih =>
    apply ih
    exact fun k h=>bound k (by simp [before,Tree.inorder,h])
  | pair b B a A m ih =>
    have low : b≤cut := bound _ (by simp [before,Tree.inorder])
    have small : ∀k∈m.before.inorder,k≤cut := fun k h=>bound k (by simp [before,Tree.inorder,h])
    simp [mixed,show ¬cut<b by omega,ih small]

theorem mixed_le_one (cut : Nat) (m : NearMatch) (sort : m.before.Ordered) : mixed cut m≤1 := by
  induction m with
  | source => exact Nat.zero_le _
  | single a A m ih => exact ih (inside sort).1
  | pair b B a A m ih =>
    let I:=inside (inside sort).1
    by_cases cross:a≤cut ∧ cut<b
    · have lower : ∀k∈m.before.inorder,k≤cut := fun k h=>Nat.le_trans (Nat.le_of_lt (I.2 k h)) cross.1
      simp [mixed,cross,zero_mixed _ _ lower]
    · simpa [mixed,cross] using ih I.1

theorem near_singles (cut : Nat) (m : NearMatch) : (nearCut cut m).singles≤m.singles+mixed cut m := by
  induction m with
  | source => simp [nearCut,singles,mixed]
  | single a A m ih => by_cases ha:a≤cut <;> simp [nearCut,ha,singles,mixed] <;> omega
  | pair b B a A m ih =>
    by_cases hb:b≤cut
    · simp [nearCut,hb,singles,mixed,show ¬cut<b by omega,ih]
    · have bh:cut<b := by omega
      by_cases ha:a≤cut <;> simp [nearCut,hb,ha,singles,mixed,bh] <;> omega


theorem split_pairs (cut : Nat) (m : NearMatch) (sort : m.before.Ordered) :
    m.pairs=(nearCut cut m).pairs+farPairs cut m+mixed cut m := by
  induction m with
  | source => rfl
  | single a A m ih =>
    have stepIH:=ih (inside sort).1
    by_cases ha:a≤cut <;> simp [pairs,nearCut,ha,farPairs,mixed] <;> omega
  | pair b B a A m ih =>
    have stepIH:=ih (inside (inside sort).1).1
    have ab:a<b := (inside sort).2 _ (by simp [Tree.inorder])
    by_cases hb:b≤cut
    · have ha:a≤cut:=by omega
      simp [nearCut,hb,pairs,farPairs,mixed,ha,show ¬cut<a by omega,show ¬cut<b by omega]
      omega
    · have bh:cut<b:=by omega
      by_cases ha:a≤cut
      · simp [nearCut,hb,ha,pairs,farPairs,mixed,bh,show ¬cut<a by omega];omega
      · simp [nearCut,hb,ha,pairs,farPairs,mixed,bh,show cut<a by omega];omega

end DequeSplay.Relaxed.NearMatch
