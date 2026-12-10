import SplaySplit.PerturbedDateRows

/-! A genuine chronological forest of perturbed destructive Splay splits.
Its rotation count is bounded by eight times its actual strict clock
records, plus its nonterminal-single budget and its operation count.
This does not yet bound the number of those records by the population. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayTraversal.Physical.Date
noncomputable section

abbrev Component := BinaryTree Nat × Height

inductive Run : Nat → List Component → Nat → Nat → Nat → Nat → Prop where
  | stop (t : Nat) (F : List Component) : Run t F 0 0 0 0
  | split (t x : Nat) (T l r : BinaryTree Nat) (h : Height) (p : Packing Nat)
      (F rest : List Component) (m rotations records extra : Nat)
      (choose : F.Perm ((T,h) :: rest)) (present : x ∈ T)
      (path : p.frames = (descend T x).2) (result : p.finish T x = .node x l r)
      (next : Run (t+1) ((l,paint h t T x) :: (r,paint h t T x) :: rest)
        m rotations records extra) :
      Run t F (m+1) (p.frames.length+rotations) ((marks h T x).card+records) (p.extra+extra)

private def deficit (c : Component) := c.1.toKeyList.length - (firmKeys c.2 c.1).card
private def Inv (t : Nat) (c : Component) := c.1.IsBST ∧ Valid c.2 c.1 ∧ Cold c.2 t c.1

private theorem split_stock (h : Height) (x : Nat) (l r : BinaryTree Nat) :
    (firmKeys h (.node x l r)).card ≤ 1 + (firmKeys h l).card + (firmKeys h r).card := by
  classical
  have subset : firmKeys h (.node x l r) ⊆ insert x (firmKeys h l ∪ firmKeys h r) := by
    intro y ym
    obtain ⟨a,b,sub,ca,cb⟩ := mem_firmKeys.mp ym
    cases sub with
    | root => simp
    | left child => exact mem_insert_of_mem (mem_union_left _ (mem_firmKeys.mpr ⟨a,b,child,ca,cb⟩))
    | right child => exact mem_insert_of_mem (mem_union_right _ (mem_firmKeys.mpr ⟨a,b,child,ca,cb⟩))
  have s := card_le_card subset
  have i := card_insert_le x (firmKeys h l ∪ firmKeys h r)
  have u := card_union_le (s := firmKeys h l) (t := firmKeys h r)
  omega

private theorem fits (h : Height) (T : BinaryTree Nat) :
    (firmKeys h T).card ≤ T.toKeyList.length :=
  (firms_le_size h T).trans (List.toFinset_card_le _)

private theorem step_price {T l r : BinaryTree Nat} {h : Height} {t x : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2)
    (ok : Inv t (T,h)) (present : x ∈ T) (result : p.finish T x = .node x l r) :
    let h' := paint h t T x
    p.frames.length + 2 * (deficit (l,h') + deficit (r,h')) ≤
      8 * (marks h T x).card + p.extra + 1 + 2 * deficit (T,h) := by
  dsimp only
  obtain ⟨bst,valid,fresh⟩ := ok
  have one := p.rotation_row_bill path bst present fresh valid
  rw [result] at one
  dsimp only at one
  have stock := split_stock (paint h t T x) x l r
  have size := p.finish_keys path
  rw [result] at size
  have dims := congrArg List.length size
  simp only [toKeyList,List.length_append,List.length_cons,List.length_nil] at dims
  have lf := fits (paint h t T x) l
  have rf := fits (paint h t T x) r
  have orig := fits h T
  simp only [deficit]
  omega

private theorem split_inv {t x : Nat} {T l r : BinaryTree Nat} {h : Height}
    {F rest : List Component} (p : Packing Nat) (path : p.frames = (descend T x).2)
    (ok : ∀ c ∈ F, Inv t c) (choose : F.Perm ((T,h) :: rest)) (present : x ∈ T)
    (result : p.finish T x = .node x l r) :
    ∀ c ∈ (l,paint h t T x) :: (r,paint h t T x) :: rest, Inv (t+1) c := by
  have before := ok (T,h) (choose.mem_iff.mpr List.mem_cons_self)
  have after := p.row_valid path before.1 present before.2.2 before.2.1
  have fresh := next_fresh x before.2.2
  have bst := p.finish_bst path before.1
  rw [result] at after bst
  have newCold : Cold (paint h t T x) ((t+1 : Nat) : Int) (p.finish T x) := by
    intro y ym
    apply fresh y
    rw [mem_iff_mem_toKeyList,p.finish_keys path] at ym
    exact Date.next_member.2 (mem_iff_mem_toKeyList.mpr ym)
  rw [result] at newCold
  intro c cm
  rcases List.mem_cons.mp cm with rfl | more
  · exact ⟨IsBST_left_of_IsBST bst,after.2.2.1,fun y ym => newCold y (.left ym)⟩
  rcases List.mem_cons.mp more with rfl | rem
  · exact ⟨IsBST_right_of_IsBST bst,after.2.2.2,fun y ym => newCold y (.right ym)⟩
  · obtain ⟨order,vld,older⟩ := ok c (choose.mem_iff.mpr (List.mem_cons_of_mem _ rem))
    exact ⟨order,vld,fun y ym => by have := older y ym; omega⟩

private theorem ledger {t F m a z R} (run : Run t F m a z R) (ok : ∀ c ∈ F, Inv t c) :
    a ≤ 8*z + R + m + 2*(F.map deficit).sum := by
  induction run with
  | stop => exact Nat.zero_le _
  | split t x T l r h p F rest m a z R choose present path result next ih =>
    have before := ok (T,h) (choose.mem_iff.mpr List.mem_cons_self)
    have tail := ih (split_inv p path ok choose present result)
    have row := step_price p path before present result
    rw [(choose.map deficit).sum_eq]
    simp only [List.map_cons,List.sum_cons] at tail ⊢
    dsimp only at row
    omega

/-- No rearrangement of native costs: this is the actual forest run,
including both genuine daughters and arbitrary component interleavings. -/
theorem rotations_by_records (T : BinaryTree Nat) (bst : T.IsBST) {m a z R : Nat}
    (run : Run 1 [(T,initial T)] m a z R) : a ≤ 8*z + R + m := by
  have ok : ∀ c ∈ [(T,initial T)], Inv 1 c := by
    simp only [List.mem_singleton,forall_eq]
    exact ⟨bst,initial_valid bst,initial_fresh T⟩
  have price := ledger run ok
  have stock := firms_initial_size T (initial_firm bst)
  have nd := ((IsBST_iff_toKeyList_sorted _).mp bst).nodup
  simpa [deficit,stock,List.toFinset_card_of_nodup nd] using price

theorem visits_by_records (T : BinaryTree Nat) (bst : T.IsBST) {m a z R : Nat}
    (run : Run 1 [(T,initial T)] m a z R) : a + m ≤ 8*z + R + 2*m := by
  have row := rotations_by_records T bst run
  omega

end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.rotations_by_records
#print axioms SplaySplit.Perturbed.visits_by_records
