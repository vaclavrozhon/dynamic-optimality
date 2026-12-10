import SplayTraversal.DateFour

/-! An arbitrary chronological sequence of true bottom-up Splay splits.
The fresh, strict geometric records are computed from the actual Splay
path clocks. Their size controls the full physical split work. -/
namespace TraversalReview.SplaySplit
open BinaryTree SplayTree SplayOrdinary Finset
open SplayTraversal.Physical SplayTraversal.Physical.Date
noncomputable section

abbrev Component := BinaryTree Nat × Height

/-- Clocks are per active component. Splitting paints the full path before detaching
both sons of the requested root. Independent components may be chosen in any order. -/
inductive Run : Nat → List Component → Nat → Nat → Nat → Prop where
  | stop (t : Nat) (F : List Component) : Run t F 0 0 0
  | split (t x : Nat) (T l r : BinaryTree Nat) (h : Height) (F rest : List Component)
      (m rotations records : Nat) (choose : F.Perm ((T,h)::rest)) (present : x∈T)
      (result : splay T x = .node x l r)
      (next : Run (t+1) ((l,paint h t T x)::(r,paint h t T x)::rest) m rotations records) :
      Run t F (m+1) ((descend T x).2.length+rotations) ((marks h T x).card+records)

private def deficit (c : Component) := c.1.toKeyList.length-(firmKeys c.2 c.1).card
private def Inv (t : Nat) (c : Component) := c.1.IsBST ∧ Valid c.2 c.1 ∧ Cold c.2 t c.1

private theorem split_stock (h : Height) (x : Nat) (l r : BinaryTree Nat) :
    (firmKeys h (.node x l r)).card ≤ 1+(firmKeys h l).card+(firmKeys h r).card := by
  classical
  have subset : firmKeys h (.node x l r) ⊆ insert x (firmKeys h l∪firmKeys h r) := by
    intro y ym
    obtain ⟨a,b,sub,ca,cb⟩:=mem_firmKeys.mp ym
    cases sub with
    | root => simp
    | left child => exact mem_insert_of_mem (mem_union_left _ (mem_firmKeys.mpr ⟨a,b,child,ca,cb⟩))
    | right child => exact mem_insert_of_mem (mem_union_right _ (mem_firmKeys.mpr ⟨a,b,child,ca,cb⟩))
  have s:=card_le_card subset
  have i:=card_insert_le x (firmKeys h l∪firmKeys h r)
  have u:=card_union_le (s:=firmKeys h l) (t:=firmKeys h r)
  omega

private theorem fits (h : Height) (T : BinaryTree Nat) : (firmKeys h T).card≤T.toKeyList.length :=
  (firms_le_size h T).trans (List.toFinset_card_le _)

private theorem step_price {T l r : BinaryTree Nat} {h:Height} {t x:Nat}
    (ok : Inv t (T,h)) (present:x∈T) (result:splay T x=.node x l r) :
    let h':=paint h t T x
    (descend T x).2.length+2*(deficit (l,h')+deficit (r,h')) ≤
      4*(marks h T x).card+2*deficit (T,h) := by
  dsimp only
  obtain ⟨bst,valid,fresh⟩:=ok
  have one:=rotation_four_row bst present fresh valid
  rw [result] at one
  dsimp only at one
  have stock:=split_stock (paint h t T x) x l r
  have size:=toKeyList_splay T x
  rw [result] at size
  have dims:=congrArg List.length size
  simp only [toKeyList,List.length_append,List.length_cons,List.length_nil] at dims
  have lf:=fits (paint h t T x) l
  have rf:=fits (paint h t T x) r
  have orig:=fits h T
  simp only [deficit]
  omega

private theorem split_inv {t x : Nat} {T l r : BinaryTree Nat} {h : Height} {F rest : List Component}
    (ok : ∀c∈F,Inv t c) (choose : F.Perm ((T,h)::rest)) (present : x∈T)
    (result : splay T x=.node x l r) :
    ∀c∈(l,paint h t T x)::(r,paint h t T x)::rest, Inv (t+1) c := by
  have before:=ok (T,h) (choose.mem_iff.mpr List.mem_cons_self)
  have after:=row_valid before.1 present before.2.2 before.2.1
  have fresh:=next_fresh x before.2.2
  have bst:=IsBST_splay T x before.1
  rw [result] at after fresh bst
  intro c cm
  rcases List.mem_cons.mp cm with rfl|more
  · exact ⟨IsBST_left_of_IsBST bst,after.2.2.1,fun y ym=>fresh y (.left ym)⟩
  rcases List.mem_cons.mp more with rfl|rem
  · exact ⟨IsBST_right_of_IsBST bst,after.2.2.2,fun y ym=>fresh y (.right ym)⟩
  · obtain ⟨order,vld,older⟩:=ok c (choose.mem_iff.mpr (List.mem_cons_of_mem _ rem))
    exact ⟨order,vld,fun y ym=>by have := older y ym;omega⟩

private theorem ledger {t F m a z} (run : Run t F m a z) (ok : ∀c∈F,Inv t c) :
    a ≤ 4*z+2*(F.map deficit).sum := by
  induction run with
  | stop => exact Nat.zero_le _
  | split t x T l r h F rest m a z choose present result next ih =>
    have before:=ok (T,h) (choose.mem_iff.mpr List.mem_cons_self)
    have tail:=ih (split_inv ok choose present result)
    have row:=step_price before present result
    rw [(choose.map deficit).sum_eq]
    simp only [List.map_cons,List.sum_cons] at tail ⊢
    dsimp only at row
    omega

/-- The sum of the actual rotation counts is at most four times the number
of strict pre-row records on the Splay path-clock profile, including each source
as a record. This applies to every prefix and any interleaving of the two daughters. -/
theorem rotations_by_strict_records (T : BinaryTree Nat) (bst : T.IsBST) {m a z : Nat}
    (run : Run 1 [(T,initial T)] m a z) : a≤4*z := by
  have ok : ∀c∈[(T,initial T)],Inv 1 c := by
    simp only [List.mem_singleton,forall_eq]
    exact ⟨bst,initial_valid bst,initial_fresh T⟩
  have price:=ledger run ok
  have stock:=firms_initial_size T (initial_firm bst)
  have nd:=((IsBST_iff_toKeyList_sorted _).mp bst).nodup
  simpa [deficit,stock,List.toFinset_card_of_nodup nd] using price

private theorem count_records {t F m a z} (run : Run t F m a z) (ok : ∀c∈F,Inv t c) :
    m≤z ∧ z≤a+m := by
  classical
  induction run with
  | stop => exact ⟨by omega,by omega⟩
  | split t x T l r h F rest m a z choose present result next ih =>
    have before:=ok (T,h) (choose.mem_iff.mpr List.mem_cons_self)
    obtain ⟨lo,hi⟩:=ih (split_inv ok choose present result)
    have marked:x∈marks h T x:=mem_filter.2
      ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 present),present,fun v _ ne low high=>by omega⟩
    have positive:=(show 0 < (marks h T x).card from Finset.card_pos.mpr ⟨x,marked⟩)
    have path:=congrArg List.length (visited_native before.1 present)
    have subset : marks h T x⊆(visited T x).toFinset := fun y ym=>
      List.mem_toFinset.mpr (strict_seen before.1 (valid_heap before.2.1) present (mem_filter.mp ym).2)
    have included: (marks h T x).card ≤ (visited T x).length :=
      (card_le_card subset).trans (List.toFinset_card_le _)
    simp only [List.length_append,List.length_reverse,List.length_map,List.length_singleton] at path
    omega

/-- Physical visits count one additional pivot per operation, exactly. -/
theorem records_and_visits (T : BinaryTree Nat) (bst : T.IsBST) {m a z : Nat}
    (run : Run 1 [(T,initial T)] m a z) : m≤z ∧ z≤a+m ∧ a+m≤5*z := by
  have ok : ∀c∈[(T,initial T)],Inv 1 c := by
    simp only [List.mem_singleton,forall_eq]
    exact ⟨bst,initial_valid bst,initial_fresh T⟩
  obtain ⟨small,lower⟩:=count_records run ok
  have upper:=rotations_by_strict_records T bst run
  exact ⟨small,lower,by omega⟩

end
end TraversalReview.SplaySplit
#print axioms TraversalReview.SplaySplit.rotations_by_strict_records
#print axioms TraversalReview.SplaySplit.records_and_visits
