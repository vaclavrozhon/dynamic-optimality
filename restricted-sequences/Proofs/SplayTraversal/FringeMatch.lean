import SplayTraversal.FringeSeal

/-! The contacts of an exterior row form exactly the matched prefix, with a
single recorded contact when a physical pair crosses the near cutoff. -/
namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

def contacts : Matching → List Nat
  | .done _ => []
  | .single y _ m => y::contacts m
  | .pair y _ z _ m => y::z::contacts m

def links : Matching → List (Nat×Nat)
  | .done _ => []
  | .single _ _ m => links m
  | .pair y _ z _ m => (y,z)::links m

def rest : Matching → Tree
  | .done t => t
  | .single _ _ m | .pair _ _ _ _ m => rest m

def winners : Matching → List Nat
  | .done _=>[]
  | .single y _ m=>y::winners m
  | .pair _ _ z _ m=>z::winners m

theorem contour_before (m : Matching) :
    rightSpine m.before=contacts m++rightSpine (rest m) := by
  induction m <;> simp_all [Matching.before,rest,contacts,rightSpine]

theorem contour_after (m : Matching) :
    rightSpine m.after=winners m++rightSpine (rest m) := by
  induction m <;> simp_all [Matching.after,rest,winners,rightSpine]

def nearKeys : NearMatch → List Nat
  | .source x _ => [x]
  | .single y _ m => y::nearKeys m
  | .pair y _ z _ m => y::z::nearKeys m

theorem near_spine (m : NearMatch) : leftSpine m.before=nearKeys m := by
  induction m <;> simp_all [NearMatch.before,nearKeys,leftSpine]

def retain (cut : Nat) : NearMatch→Matching
  | .source _ tail=>.done (aboveFlip cut id tail)
  | .single x X m=>
    if x≤cut then .done (aboveFlip cut id X) else
      .single x (aboveFlip cut id X) (retain cut m)
  | .pair y Y x X m=>
    if y≤cut then .done (aboveFlip cut id Y) else
      if x≤cut then .single y (aboveFlip cut id Y) (.done (aboveFlip cut id X)) else
        .pair y (aboveFlip cut id Y) x (aboveFlip cut id X) (retain cut m)

theorem retain_shape (cut : Nat) (m : NearMatch) :
    (retain cut m).before=(m.farMatch cut id).before ∧
    (retain cut m).after=(m.farMatch cut id).after := by
  induction m with
  | source => exact ⟨rfl,rfl⟩
  | single a A m ih =>
    by_cases low:a≤cut <;> simp [retain,NearMatch.farMatch,low,Matching.before,Matching.after,ih]
  | pair b B a A m ih =>
    by_cases lo:b≤cut <;> by_cases lo2:a≤cut <;>
      simp [retain,NearMatch.farMatch,lo,lo2,Matching.before,Matching.after,ih]

private theorem small_tail {cut : Nat} (m : NearMatch) (small : ∀k∈m.before.inorder,k≤cut) :
    (nearKeys m).filter (fun x=>decide (cut<x))=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨member,lt⟩:=List.mem_filter.mp hx
  rw [←near_spine] at member
  exact Nat.not_lt.mpr (small x ((spine_members _).1 x member)) (of_decide_eq_true lt)

theorem retain_contacts (cut : Nat) (m : NearMatch) (small : m.sourceName≤cut)
    (ord : m.before.Ordered) :
    contacts (retain cut m)=(nearKeys m).filter (fun x=>decide (cut<x)) := by
  induction m with
  | source x tail =>
    change x≤cut at small
    simp [retain,contacts,nearKeys,small.not_gt]
  | single a A m ih =>
    have ⟨mord,_,ml,_⟩:=node_bounds ord
    by_cases low:a≤cut
    · have skip:=small_tail m (fun k hk=>(ml _ hk).le.trans low)
      simp [retain,contacts,nearKeys,low,low.not_gt,skip]
    · simp [retain,contacts,nearKeys,low,Nat.lt_of_not_ge low,ih small mord]
  | pair b B a A m ih =>
    have ⟨inner,_,bl,_⟩:=node_bounds ord
    have ⟨mord,_,ml,_⟩:=node_bounds inner
    have ab:a<b := bl _ (by simp [Tree.inorder])
    by_cases highB:b≤cut
    · have low : a≤cut := ab.le.trans highB
      have skip:=small_tail m (fun k hk=>(ml _ hk).le.trans low)
      simp [retain,contacts,nearKeys,highB,highB.not_gt,low.not_gt,skip]
    · by_cases highA:a≤cut
      · have skip:=small_tail m (fun k hk=>(ml _ hk).le.trans highA)
        simp [retain,contacts,nearKeys,highB,Nat.lt_of_not_ge highB,highA,highA.not_gt,skip]
      · simp [retain,contacts,nearKeys,highB,Nat.lt_of_not_ge highB,highA,Nat.lt_of_not_ge highA,ih small mord]

/-- The queried minimum of the clipped search is present, so its true path
covers the full projected contour, all the way to the endpoint. -/
theorem own_left {x hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (has : x∈T)
    (le : x≤hi) : hitsIn x hi T x=leftSpine (clip x hi T) := by
  induction T with
  | nil => exact False.elim (not_mem_nil _ has)
  | node k l r il ir =>
    rcases mem_node_iff.mp has with eq|hl|hr
    · subst k
      have empty:=clip_empty_below x hi l (fun k h=>lt_of_IsBST_left _ _ _ bst h)
      simp [hitsIn,visited,clip,le.not_gt,empty,inRange,le,leftSpine]
    · have lt:=lt_of_IsBST_left _ _ _ bst hl
      have go:=il (IsBST_left_of_IsBST bst) hl
      by_cases cap:k≤hi
      · simpa [hitsIn,visited,lt.ne,lt,inRange,lt.le,cap,clip,lt.not_gt,cap.not_gt,leftSpine] using congrArg (List.cons k) go
      · simpa [hitsIn,visited,lt.ne,lt,inRange,cap,clip,lt.not_gt,Nat.lt_of_not_ge cap] using go
    · have gt:=gt_of_IsBST_right _ _ _ bst hr
      simpa [hitsIn,visited,gt.ne',gt.not_gt,inRange,gt.not_ge,clip,gt] using ir (IsBST_right_of_IsBST bst) hr

theorem subrange {x lo hi : Nat} (T : BinaryTree Nat) (out : x<lo) :
    (hitsIn x hi T x).filter (fun k=>decide (lo-1<k))=hitsIn lo hi T x := by
  unfold hitsIn
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases lower : lo≤a <;> by_cases upper : a≤hi <;>
    simp [inRange,lower,upper,show (lo-1<a) ↔ lo≤a by omega]; omega

theorem matched_from_left {x lo hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST)
    (has : x∈T) (out : x<lo) (bounds : lo≤hi) :
    ∃m : Matching, m.before=reverseTree (clip lo hi T) ∧
      m.after=reverseTree (clip lo hi (splay T x)) ∧ contacts m=hitsIn lo hi T x := by
  obtain ⟨q,pre,post,src,_⟩:=actual_near T bst has (show x≤hi by omega)
  have small:q.sourceName≤lo-1 := by omega
  have ord:q.before.Ordered := pre ▸ clip_order x hi T bst
  obtain ⟨bp,ap,_,_⟩:=q.far_spec (lo-1) id small ord
  obtain ⟨b',a'⟩:=retain_shape (lo-1) q
  refine ⟨retain (lo-1) q,b'.trans (bp.trans (pre ▸ cut_view (by omega) (by omega) bounds T)),
    a'.trans (ap.trans (post ▸ cut_view (by omega) (by omega) bounds (splay T x))),?_⟩
  rw [retain_contacts (lo-1) q small ord,←near_spine,pre,←own_left T bst has (by omega)]
  exact subrange _ out



theorem rename_contacts (f : Nat→Nat) (m : Matching) :
    contacts (renameMatch f m)=(contacts m).map f := by
  induction m <;> simp_all [renameMatch,contacts]

theorem inv_hits {x N lo hi : Nat} (T : BinaryTree Nat) (xn : x≤N) (hn : hi≤N)
    (ln : lo≤N) (b : ∀k∈T,k≤N) :
    (hitsIn (N-hi) (N-lo) (invT N T) (N-x)).map (N-·)=hitsIn lo hi T x := by
  induction T with
  | nil => rfl
  | node k l r il ir =>
    have kn:=b k .here
    have bl : ∀y∈l,y≤N := fun y h=>b y (BinaryTree.mem_node_iff.mpr (.inr (.inl h)))
    have br : ∀y∈r,y≤N := fun y h=>b y (BinaryTree.mem_node_iff.mpr (.inr (.inr h)))
    have same : inRange (N-hi) (N-lo) (N-k)=inRange lo hi k := by
      simp only [inRange,decide_eq_decide]; omega
    have ret : N-(N-k)=k := by omega
    rcases Nat.lt_trichotomy x k with lt|eq|gt
    · have left:=il bl
      change (List.map _ ((visited _ _).filter _))=(visited _ _).filter _ at left
      cases inr : inRange lo hi k <;>
        simp [hitsIn,invT,visited,lt,lt.ne,show N-x≠N-k by omega,
          show ¬N-x<N-k by omega,same,inr,left,ret]
    · subst k
      cases inr : inRange lo hi x <;> simp [hitsIn,invT,visited,same,inr,ret]
    · have right:=ir br
      change (List.map _ ((visited _ _).filter _))=(visited _ _).filter _ at right
      cases inr : inRange lo hi k <;>
        simp [hitsIn,invT,visited,gt.not_gt,gt.ne',show N-x≠N-k by omega,
          show N-x<N-k by omega,same,inr,right,ret]

theorem matched_from_right {x lo hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST)
    (has : x∈T) (out : hi<x) (bounds : lo≤hi) :
    ∃m : Matching, m.before=clip lo hi T ∧
      m.after=clip lo hi (splay T x) ∧ contacts m=hitsIn lo hi T x := by
  let N := T.toKeyList.sum+x+hi
  have b : ∀k∈T,k≤N := by
    intro k hk
    have a : k≤T.toKeyList.sum := List.single_le_sum (fun a _=>Nat.zero_le a)
      k (BinaryTree.mem_iff_mem_toKeyList.mp hk)
    dsimp [N]; omega
  have bn := b _ has
  have key : N-x∈invT N T := by
    rw [BinaryTree.mem_iff_mem_toKeyList,inv_keys]
    exact List.mem_map.mpr ⟨x,List.mem_reverse.mpr (BinaryTree.mem_iff_mem_toKeyList.mp has),rfl⟩
  obtain ⟨m,ma,mb,mc⟩:=matched_from_left (invT N T) (inv_bst bst b) key
    (lo:=N-hi) (hi:=N-lo) (by omega) (by omega)
  rw [clip_reflect T b (by omega) (by omega)] at ma
  rw [inv_splay bn b,clip_reflect (splay T x) (splay_bounded T b x) (by omega) (by omega)] at mb
  exact ⟨renameMatch (N-·) m,(renameMatch_before ..).trans (ma ▸ undo _ _ (clip_bounded T b)),
    (renameMatch_after ..).trans (mb ▸ undo _ _ (clip_bounded (splay T x) (splay_bounded T b x))),
    (rename_contacts ..).trans (mc ▸ inv_hits T bn (by omega) (by omega) b)⟩

#print axioms matched_from_left
#print axioms matched_from_right
end SplayTraversal.Fringe
