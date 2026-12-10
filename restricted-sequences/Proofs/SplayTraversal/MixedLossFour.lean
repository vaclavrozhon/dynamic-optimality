import SplayTraversal.MixedLedgerDefs

/-! After an exterior loss that is ever revisited, its original post-row
subtree contains one of four actual fixed ranks. Different losses cannot
share a rank. This argument applies to sparse and full dictionaries. -/
namespace SplayTraversal.Physical.Mixed
open SplayTree BinaryTree Finset SplayOrdinary Transfer
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {t : BinaryTree Nat} {w : Fin n → Nat}

/-- If a post-row subtree is ever entered again there is a later request in it. -/
theorem later_pivot {i : Fin n} {y : Nat} (bst : t.IsBST) (has : ∀i, w i ∈ t)
    (seen : y ∈ path t w i) (later : ∃ j : Fin n, i < j ∧ y ∈ path t w j) :
    ∃j : Fin n, i < j ∧ w j ∈ cone (splay (state t w i) (w i)) y := by
  obtain ⟨j,ij,hit⟩ := later
  have pre := seq_bst bst w i.castSucc
  have post := IsBST_splay _ (w i) pre
  obtain ⟨l,r,eq,sub⟩ := cone_whole post (Date.next_member.2 (visited_mem seen))
  rw [eq]
  by_contra! never
  have atI : WholeSubtree (.node y l r) (splaySeq t w i.succ) := by
    rwa [splaySeq_succ]
  have atJ := seq_hit_root_iff w bst has i.succ j ij atI (fun k ki _ => never k ki)
  exact never j ij (atJ.1 hit)

private def below (C : Calendar t w) (i : Fin n) :=
  (univ.filter fun j : Fin n => i < j ∧ w j < C.lo i).image w
private def above (C : Calendar t w) (i : Fin n) :=
  (univ.filter fun j : Fin n => i < j ∧ C.hi i < w j).image w

private def lowerGuard (C : Calendar t w) (i : Fin n) :=
  if h : (below C i).Nonempty then (below C i).max' h else w i
private def upperGuard (C : Calendar t w) (i : Fin n) :=
  if h : (above C i).Nonempty then (above C i).min' h else w i

private def guards (C : Calendar t w) (i : Fin n) : Finset Nat :=
  {C.lo i, C.hi i, lowerGuard C i, upperGuard C i}

private theorem guarded (C : Calendar t w) {i j : Fin n} {y : Nat}
    (ij : i < j) (outside_ : y < C.lo i ∨ C.hi i < y) (seen : y ∈ path t w i) :
    ∃z ∈ guards C i, (∃k, w k = z) ∧ min y (w j) ≤ z ∧ z ≤ max y (w j) := by
  by_cases low : w j < C.lo i
  · have member : w j ∈ below C i := mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ij,low⟩,rfl⟩
    let h : (below C i).Nonempty := ⟨_,member⟩
    have ticket := (below C i).max'_mem h
    obtain ⟨k,km,eq⟩ := mem_image.mp ticket
    obtain ⟨ik,klo⟩ := (mem_filter.mp km).2
    have bound := C.separatesLow i k ik klo y seen
    have a := (below C i).le_max' _ member
    refine ⟨lowerGuard C i, by simp [guards], ?_⟩
    rw [lowerGuard,dite_eq_left h]
    exact ⟨⟨k,eq⟩, (min_le_right ..).trans a, (eq ▸ bound.le).trans (le_max_left ..)⟩
  by_cases high : C.hi i < w j
  · have member : w j ∈ above C i := mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ij,high⟩,rfl⟩
    let h : (above C i).Nonempty := ⟨_,member⟩
    have ticket := (above C i).min'_mem h
    obtain ⟨k,km,eq⟩ := mem_image.mp ticket
    obtain ⟨ik,khi⟩ := (mem_filter.mp km).2
    have bound := C.separatesHigh i k ik khi y seen
    have a := (above C i).min'_le _ member
    refine ⟨upperGuard C i, by simp [guards], ?_⟩
    rw [upperGuard,dite_eq_left h]
    exact ⟨⟨k,eq⟩, (min_le_left ..).trans (eq ▸ bound.le), a.trans (le_max_right ..)⟩
  rcases outside_ with yl|yh
  · exact ⟨C.lo i,by simp [guards],C.low_request i,(min_le_left ..).trans yl.le,
      (Nat.le_of_not_gt low).trans (le_max_right ..)⟩
  · exact ⟨C.hi i,by simp [guards],C.high_request i,(min_le_right ..).trans (Nat.le_of_not_gt high),
      yh.le.trans (le_max_left ..)⟩

theorem four_later_losses (C : Calendar t w) (bst : t.IsBST) (has : ∀i, w i ∈ t) (i : Fin n) :
    (exteriorLoss t w i (C.lo i) (C.hi i) \ terminal t w i).card ≤ 4 := by
  let E := exteriorLoss t w i (C.lo i) (C.hi i) \ terminal t w i
  let T := state t w i
  let afterT := splay T (w i)
  have before := seq_bst bst w i.castSucc
  have hasI := seq_member (has i) w i.castSucc
  have after_ := IsBST_splay T (w i) before
  have lost {y : Nat} (ym : y ∈ E) : y ∈ loss t w i :=
    List.mem_toFinset.1 (mem_filter.mp (mem_sdiff.mp ym).1).1
  have deliver (y : Nat) (ym : y ∈ E) : ∃z ∈ guards C i, z ∈ cone afterT y := by
    have h := mem_sdiff.mp ym
    have out := (mem_filter.mp h.1).2
    have seen := Date.loss_seen before hasI (lost ym)
    have later : ∃j : Fin n, i < j ∧ y ∈ path t w j := by
      by_contra! no
      exact h.2 (mem_filter.mpr ⟨List.mem_toFinset.2 seen,no⟩)
    obtain ⟨j,ij,within⟩ := later_pivot bst has seen later
    obtain ⟨z,zm,⟨k,keq⟩,l,r⟩ := guarded C ij out seen
    have zlive : z ∈ afterT := keq ▸ Date.next_member.2 (seq_member (has k) w i.castSucc)
    exact ⟨z,zm,cone_convex after_ (Date.next_member.2 (visited_mem seen)) within zlive l r⟩
  choose mark chosen inside using deliver
  have c : E.card ≤ (guards C i).card := by
    let tag (p : E) : guards C i := ⟨mark _ p.property, chosen _ p.property⟩
    have inj : Function.Injective tag := by
      intro a b eq
      have same := congrArg Subtype.val eq
      change mark _ a.property = mark _ b.property at same
      apply Subtype.ext
      exact disjoint_losing_cones before hasI (lost a.property) (lost b.property)
        (inside _ a.property) (by rw [same]; exact inside _ b.property)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective tag inj
  have cap : (guards C i).card ≤ 4 := by
    unfold guards
    grw [card_insert_le,card_insert_le,card_insert_le,card_singleton]
  exact c.trans cap

end
end SplayTraversal.Physical.Mixed
#print axioms SplayTraversal.Physical.Mixed.four_later_losses
