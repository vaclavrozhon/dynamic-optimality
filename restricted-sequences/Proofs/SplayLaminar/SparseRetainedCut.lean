import SplayLaminar.SparseRetainedLive
import SplayLaminar.SparseAtomCuts
import SplayLaminar.LeftCut

/-! A surviving requested daughter makes the sparse owner projection
strict across that side of the query. This identifies every original
physical key that survives an extremal retained request. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (E : PartialExecution) (pos : 0<E.dates)

private theorem owned_of_equal {t : Fin E.dates} {y : Nat} (eq : E.project pos y=E.word t) :
    E.Own t y := by
  have et : E.owner pos y=t := E.skeleton.word_injective eq
  exact et ▸ E.owner_spec pos y

theorem project_above {t : Fin E.dates} {y z : Nat} (right : z∈(E.skeleton.row t.val).right) :
    E.word t<E.project pos y ↔ E.word t<y := by
  have mono:=E.project_mono pos
  have fixed:=E.project_fixed pos t
  have zm : z∈(E.skeleton.row t.val).tree:=mem_node_iff.2 (.inr (.inr right))
  have zh:=((E.skeleton.source_side t.isLt zm).2).2 right
  constructor
  · intro beyond
    by_contra! opposite
    have rev:=mono opposite
    omega
  · intro beyond
    have ordered:=mono beyond.le
    rw [fixed] at ordered
    apply lt_of_le_of_ne ordered
    intro eq
    exact E.own_blocks (owned_of_equal E pos eq.symm)
      ((request_branch (E.skeleton.row_mem t.isLt)).key_mem zm)
      (E.skeleton.subtree_in_component t zm) (.inr ⟨beyond,zh⟩)

theorem project_below {t : Fin E.dates} {y z : Nat} (left : z∈(E.skeleton.row t.val).left) :
    E.project pos y<E.word t ↔ y<E.word t := by
  have mono:=E.project_mono pos
  have fixed:=E.project_fixed pos t
  have zm : z∈(E.skeleton.row t.val).tree:=mem_node_iff.2 (.inr (.inl left))
  have zl:=((E.skeleton.source_side t.isLt zm).1).2 left
  constructor
  · intro below
    by_contra! opposite
    have rev:=mono opposite
    omega
  · intro below
    have ordered:=mono below.le
    rw [fixed] at ordered
    apply lt_of_le_of_ne ordered
    intro eq
    exact E.own_blocks (owned_of_equal E pos eq)
      ((request_branch (E.skeleton.row_mem t.isLt)).key_mem zm)
      (E.skeleton.subtree_in_component t zm) (.inl ⟨below,zl⟩)

theorem after_min {R:Finset Nat} (closed:E.skeleton.Closed R) {t c y:Nat}
    (own:t∈E.skeleton.atomOwners R c) (right:∃z∈R,z∈(E.skeleton.row t).right)
    (empty:∀z∈R,z∉(E.skeleton.row t).left) :
    Live E pos R c (t+1) y ↔ Live E pos R c t y ∧ (E.skeleton.row t).key<y := by
  obtain ⟨z,zr,zm⟩:=right
  let i:Fin E.dates:=⟨t,mem_range.1 (mem_filter.1 (mem_filter.1 own).1).1⟩
  exact (E.skeleton.after_min closed own ⟨z,zr,zm⟩ empty).trans
    (and_congr_right (fun _=>project_above E pos (t:=i) zm))

theorem after_max {R:Finset Nat} (closed:E.skeleton.Closed R) {t c y:Nat}
    (own:t∈E.skeleton.atomOwners R c) (left:∃z∈R,z∈(E.skeleton.row t).left)
    (empty:∀z∈R,z∉(E.skeleton.row t).right) :
    Live E pos R c (t+1) y ↔ Live E pos R c t y ∧ y<(E.skeleton.row t).key := by
  obtain ⟨z,zr,zm⟩:=left
  let i:Fin E.dates:=⟨t,mem_range.1 (mem_filter.1 (mem_filter.1 own).1).1⟩
  exact (E.skeleton.after_max closed own ⟨z,zr,zm⟩ empty).trans
    (and_congr_right (fun _=>project_below E pos (t:=i) zm))

def Span (R:Finset Nat) (c l h:Nat) := l≤h ∧ ∀y∈E.initial,
    l≤y ∧ y≤h ↔ color (E.skeleton.forkNames R) y=c

theorem live_zero {R:Finset Nat} (closed:E.skeleton.Closed R) (keep:(E.skeleton.rowsOf R).Nonempty)
    {c y:Nat} : Live E pos R c 0 y ↔ color (E.skeleton.forkNames R) y=c := by
  constructor
  · exact color_at E pos
  · intro eq
    exact E.skeleton.before_first_own closed keep (fun _ _=>Nat.zero_le _)
      (projection_requested E pos y) ((E.project_color pos R y).symm.trans eq)

theorem rising_live {R:Finset Nat} (closed:E.skeleton.Closed R) (keep:(E.skeleton.rowsOf R).Nonempty)
    {c l h b t y:Nat} (span:Span E R c l h)
    (right:∀s<b,s∈E.skeleton.atomOwners R c →
      (∃z∈R,z∈(E.skeleton.row s).right) ∧ ∀z∈R,z∉(E.skeleton.row s).left)
    (before:t≤b) (present:y∈E.initial) :
    Live E pos R c t y ↔ E.skeleton.risingCut R c l t≤y ∧ y≤h := by
  induction t with
  | zero=>exact (live_zero E pos closed keep).trans (span.2 _ present).symm
  | succ t ih=>
    have prev:=ih (by omega)
    by_cases own:t∈E.skeleton.atomOwners R c
    · obtain ⟨r,e⟩:=right t (by omega) own
      rw [after_min E pos closed own r e,prev,E.skeleton.rising_succ,ite_eq_left own]
      omega
    · exact (E.skeleton.other_unchanged own).trans (by simpa only [E.skeleton.rising_succ,ite_eq_right own] using prev)

theorem falling_live {R:Finset Nat} (closed:E.skeleton.Closed R) (keep:(E.skeleton.rowsOf R).Nonempty)
    {c l h b t y:Nat} (span:Span E R c l h)
    (left:∀s<b,s∈E.skeleton.atomOwners R c →
      (∃z∈R,z∈(E.skeleton.row s).left) ∧ ∀z∈R,z∉(E.skeleton.row s).right)
    (before:t≤b) (present:y∈E.initial) :
    Live E pos R c t y ↔ l≤y ∧ y≤E.skeleton.fallingCut R c h t := by
  induction t with
  | zero=>exact (live_zero E pos closed keep).trans (span.2 _ present).symm
  | succ t ih=>
    have prev:=ih (by omega)
    by_cases own:t∈E.skeleton.atomOwners R c
    · obtain ⟨⟨z,zr,zm⟩,e⟩:=left t (by omega) own
      have valid:=mem_range.1 (mem_filter.1 (mem_filter.1 own).1).1
      have br:=subtree_ordered (request_branch (E.skeleton.row_mem valid)) E.skeleton.inputBST
      have below:=lt_of_IsBST_left _ _ _ br zm
      rw [after_max E pos closed own ⟨z,zr,zm⟩ e,prev,E.skeleton.falling_succ,ite_eq_left own]
      omega
    · exact (E.skeleton.other_unchanged own).trans (by simpa only [E.skeleton.falling_succ,ite_eq_right own] using prev)


theorem rising_hit {R:Finset Nat} (closed:E.skeleton.Closed R) (keep:(E.skeleton.rowsOf R).Nonempty)
    {c l h b y:Nat} {i:Fin E.dates} (span:Span E R c l h)
    (right:∀s<b,s∈E.skeleton.atomOwners R c →
      (∃z∈R,z∈(E.skeleton.row s).right) ∧ ∀z∈R,z∉(E.skeleton.row s).left)
    (before:i.val≤b) :
    y∈rowHits E.initial E.word i (E.skeleton.risingCut R c l i.val) h ↔
      y∈RealPath E i ∧ Live E pos R c i.val y := by
  rw [E.rowHits_iff]
  exact and_congr_right fun hit=>(rising_live E pos closed keep span right before (E.on_initial hit)).symm

theorem falling_hit {R:Finset Nat} (closed:E.skeleton.Closed R) (keep:(E.skeleton.rowsOf R).Nonempty)
    {c l h b y:Nat} {i:Fin E.dates} (span:Span E R c l h)
    (left:∀s<b,s∈E.skeleton.atomOwners R c →
      (∃z∈R,z∈(E.skeleton.row s).left) ∧ ∀z∈R,z∉(E.skeleton.row s).right)
    (before:i.val≤b) :
    y∈rowHits E.initial E.word i l (E.skeleton.fallingCut R c h i.val) ↔
      y∈RealPath E i ∧ Live E pos R c i.val y := by
  rw [E.rowHits_iff]
  exact and_congr_right fun hit=>(falling_live E pos closed keep span left before (E.on_initial hit)).symm

theorem source_live {R:Finset Nat} {c:Nat} {i:Fin E.dates}
    (own:i.val∈E.skeleton.atomOwners R c) : Live E pos R c i.val (E.word i) := by
  obtain ⟨row,same⟩:=mem_filter.1 own
  unfold Live
  rw [E.project_fixed pos i]
  exact ⟨same,i.val,row,le_rfl,(mem_filter.1 row).2,.inl rfl⟩

include pos in
theorem own_at_cut {R:Finset Nat} (closed:E.skeleton.Closed R) (keep:(E.skeleton.rowsOf R).Nonempty)
    {c l h b:Nat} {i:Fin E.dates} (span:Span E R c l h)
    (right:∀s<b,s∈E.skeleton.atomOwners R c →
      (∃z∈R,z∈(E.skeleton.row s).right) ∧ ∀z∈R,z∉(E.skeleton.row s).left)
    (before:i.val≤b) (own:i.val∈E.skeleton.atomOwners R c) :
    E.skeleton.risingCut R c l i.val≤E.word i ∧ E.word i≤h :=
  (rising_live E pos closed keep span right before (E.present i)).1 (source_live E pos own)

include pos in
theorem own_at_upper {R:Finset Nat} (closed:E.skeleton.Closed R) (keep:(E.skeleton.rowsOf R).Nonempty)
    {c l h b:Nat} {i:Fin E.dates} (span:Span E R c l h)
    (left:∀s<b,s∈E.skeleton.atomOwners R c →
      (∃z∈R,z∈(E.skeleton.row s).left) ∧ ∀z∈R,z∉(E.skeleton.row s).right)
    (before:i.val≤b) (own:i.val∈E.skeleton.atomOwners R c) :
    l≤E.word i ∧ E.word i≤E.skeleton.fallingCut R c h i.val :=
  (falling_live E pos closed keep span left before (E.present i)).1 (source_live E pos own)

#print axioms rising_hit
#print axioms falling_hit
#print axioms after_min
#print axioms after_max
#print axioms rising_live
#print axioms falling_live
end
end SplayLaminar.Preorder.PartialExecution.Retained
