import SplaySplit.PerturbedOwnSingles

/-! Physical lower-holder counts need only actual path adjacency.
The ordinary matching was used solely to obtain that adjacency. These
weaker statements therefore apply to every genuine perturbed packing. -/
namespace SplaySplit.Perturbed.Holder
open SplayTree BinaryTree SplayTraversal.Fringe Finset Classical
open SplayTraversal.Physical SplayTraversal.Physical.GapHolder
noncomputable section

private theorem same_owner {L : List Closing} (nd : (L.map Closing.owner).Nodup)
    {a b : Closing} (am : a∈L) (bm : b∈L) (eq : a.owner=b.owner) : a=b := by
  induction L with
  | nil => simp at am
  | cons z zs ih =>
    have away := List.nodup_cons.mp nd
    rcases List.mem_cons.mp am with rfl|ar <;> rcases List.mem_cons.mp bm with rfl|br
    · rfl
    · exact False.elim (away.1 (List.mem_map.mpr ⟨b,br,eq.symm⟩))
    · exact False.elim (away.1 (List.mem_map.mpr ⟨a,ar,eq⟩))
    · exact ih away.2 ar br

/-- At most two genuine upper frames with the specified physical lower
    holder can be opposite-paired to a lower frame on a single search. -/
theorem charged_at_most_two {T : BinaryTree Nat} (bst : T.IsBST) (x : Nat) (xt : x∈T)
    (p : Option Nat) (E : Finset Nat)
    (sites : ∀y∈E,x<y ∧ whereLower y none T=p ∧
      ∃a,a<x ∧ Adjacent y a (SplayTraversal.Physical.visited T x)) : E.card≤2 := by
  classical
  let Close (y : Nat) := ∃a, (⟨p,y,a⟩:Closing)∈endsAt x none none (visited T x)
  let A:=E.filter Close
  let B:=E.filter (fun y => ¬Close y)
  have ca : A.card≤1 := by
    apply card_le_one.mpr
    intro y ym z zm
    obtain ⟨a,ac⟩:= (mem_filter.mp ym).2
    obtain ⟨b,bc⟩:= (mem_filter.mp zm).2
    have equal:=same_owner (native_end_owners bst x) ac bc rfl
    exact congrArg Closing.upper equal
  have credit (y) (ym:y∈B) : ∃a,p=some a ∧ next a (visited T x)=some y := by
    obtain ⟨inE,fail⟩:=mem_filter.mp ym
    obtain ⟨above,owner,a,below,adjacent⟩:=sites y inE
    obtain ⟨l,r,forward|back⟩:=adjacent
    · exact False.elim (fail ⟨a,owner ▸ closing_site bst x y a above below l r forward⟩)
    · obtain ⟨pEq,nxt⟩:=opening_site bst x y a below l r back
      exact ⟨a,owner.symm.trans pEq,nxt⟩
  have cb : B.card≤1 := by
    apply card_le_one.mpr
    intro y ym z zm
    obtain ⟨a,pa,ay⟩:=credit y ym
    obtain ⟨b,pb,bz⟩:=credit z zm
    obtain rfl := Option.some.inj (pa.symm.trans pb)
    exact Option.some.inj (ay.symm.trans bz)
  have both : A.card+B.card=E.card := card_filter_add_card_filter_not ..
  omega


private theorem low_sorted {T : BinaryTree Nat} (bst : T.IsBST) (x : Nat) :
    ((visited T x).filter (fun z=>decide (z<x))).Pairwise (·<·) := by
  induction T with
  | nil => simp [visited]
  | node k l r il ir =>
    by_cases same:x=k
    · simp [visited,same]
    by_cases left:x<k
    · simpa [visited,same,left,left.not_gt] using il (IsBST_left_of_IsBST bst)
    · have gt:k<x:=by omega
      simp only [visited,ite_eq_right same,ite_eq_right left,List.filter_cons,
        decide_eq_true gt,ite_true,List.pairwise_cons]
      refine ⟨?_,ir (IsBST_right_of_IsBST bst)⟩
      intro y ym
      exact gt_of_IsBST_right _ _ _ bst (visited_mem (List.mem_filter.mp ym).1)

private theorem seen_gap (lo x : Nat) (l : List Nat) (p : Option Nat)
    (sort : (l.filter (fun k=>decide (k<x))).Pairwise (·<·))
    (forward : InGap lo x p → ∀k∈l,k<x → lo≤k)
    (marked : InGap lo x p ∨ ∃k∈l,lo≤k ∧ k<x) : InGap lo x (lastLow x p l) := by
  induction l generalizing p with
  | nil => simpa [lastLow] using marked
  | cons k ks ih =>
    by_cases low:k<x
    · have ord : (k::(ks.filter (fun z=>decide (z<x)))).Pairwise (·<·) := by simpa [low] using sort
      obtain ⟨s0,s1⟩:=List.pairwise_cons.mp ord
      rw [lastLow,ite_eq_left low]
      apply ih _ s1
      · rintro ⟨z,h,ly,zy⟩ v vm vx
        obtain rfl:=Option.some.inj h
        exact ly.trans (s0 v (List.mem_filter.mpr ⟨vm,decide_eq_true vx⟩)).le
      · rcases marked with old|⟨v,vm,lv,vx⟩
        · exact .inl ⟨k,rfl,forward old k List.mem_cons_self low,low⟩
        rcases List.mem_cons.mp vm with rfl|rest
        · exact .inl ⟨_,rfl,lv,vx⟩
        · exact .inr ⟨_,rest,lv,vx⟩
    · rw [lastLow,ite_eq_right low]
      apply ih _ (by simpa [low] using sort) (fun good v vm => forward good v (List.mem_cons_of_mem _ vm))
      rcases marked with old|⟨v,vm,lv,vx⟩
      · exact .inl old
      · exact .inr ⟨_,(List.mem_cons.mp vm).resolve_left (by rintro rfl; exact low vx),lv,vx⟩


private theorem seam_boundary (lo x y a : Nat) (l r : List Nat) (prev : Option Nat)
    (above:x<y) (lower:lo≤a ∧ a<x) (clean:∀v∈l,¬gapFlags lo x v) :
    seam lo x prev (l++y::a::r)=some y := by
  induction l generalizing prev with
  | nil => simp [seam,gapFlags,above.not_gt,lower]
  | cons v vs ih =>
    simp only [List.cons_append,seam,ite_eq_right (clean v List.mem_cons_self)]
    exact ih _ (fun z zm=>clean _ (List.mem_cons_of_mem v zm))

/-- For all singles whose actual lower mate belongs to a just-retired
    physical rank interval, at most one upper endpoint had a holder outside
    that interval. Independent of the population of that interval. -/
theorem release_seam {T : BinaryTree Nat} (bst : T.IsBST) (x lo : Nat) (xt : x∈T)
    (E : Finset Nat) (sites : ∀y∈E,x<y ∧ ¬InGap lo x (whereLower y none T) ∧
      ∃a,lo≤a ∧ a<x ∧ Adjacent y a (SplayTraversal.Physical.visited T x)) : E.card≤1 := by
  classical
  have identifies (y) (ym:y∈E) : seam lo x none (visited T x)=some y := by
    obtain ⟨above,outside,a,low,ax,adjacent⟩:=sites y ym
    obtain ⟨l,r,highFirst|lowFirst⟩:=adjacent
    · have held:=actual bst x none (highFirst ▸ prefix_prior x none l y (a::r))
      have sort:=low_sorted bst x
      rw [highFirst,List.filter_append] at sort
      have early:∀v∈l,¬gapFlags lo x v:=by
        intro v vm h
        apply outside
        rw [held]
        exact seen_gap lo x l none (List.pairwise_append.mp sort).1
          (by rintro ⟨_,h,_,_⟩; cases h) (.inr ⟨v,vm,h⟩)
      rw [highFirst]
      exact seam_boundary lo x y a l r none above ⟨low,ax⟩ early
    · have held:=(opening_site bst x y a ax l r lowFirst).1
      exact False.elim (outside ⟨a,held,low,ax⟩)
  exact card_le_one.mpr (fun y ym z zm=>Option.some.inj ((identifies y ym).symm.trans (identifies z zm)))


end
end SplaySplit.Perturbed.Holder
#print axioms SplaySplit.Perturbed.Holder.charged_at_most_two
#print axioms SplaySplit.Perturbed.Holder.release_seam
