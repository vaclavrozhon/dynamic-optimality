import SplayLaminar.SparseRetainedFirst

/-! The pending final original atom owner separates the two physical
endpoints in the larger dictionary. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (E:PartialExecution) (pos:0<E.dates)

def Inside (R:Finset Nat) (c:Nat) (i:Fin E.dates) :=
  ∀y∈RealPath E i,Live E pos R c i.val y → color (E.skeleton.forkNames R) (E.word i)=c

theorem tail_alive {R:Finset Nat} (closed:E.skeleton.Closed R) (kept:(E.skeleton.rowsOf R).Nonempty)
    {c l h k t y:Nat} (span:Span E R c l h) (last:k∈E.skeleton.atomOwners R c) (tk:t≤k) (member:y∈E.initial) :
    Live E pos R c t y ↔ E.skeleton.lowerTail R c (E.skeleton.row k).key l t≤y ∧ y≤E.skeleton.upperTail R c (E.skeleton.row k).key h t := by
  induction t with
  | zero=>exact (live_zero E pos closed kept).trans (span.2 y member).symm
  | succ t ih=>
    have tk':t<k:=tk
    have prev:=ih tk'.le
    rw [E.skeleton.lower_tail_succ,E.skeleton.upper_tail_succ]
    by_cases own:t∈E.skeleton.atomOwners R c
    · rcases E.skeleton.tail_turn closed own last tk' with ⟨toward,right,left⟩|⟨toward,left,right⟩
      · rw [after_min E pos closed own right left,prev,ite_eq_left ⟨own,toward⟩,ite_eq_right (fun cond=>lt_asymm toward cond.2)]
        omega
      · rw [after_max E pos closed own left right,prev,ite_eq_right (fun cond=>lt_asymm toward cond.2),ite_eq_left ⟨own,toward⟩]
        omega
    · rw [show Live E pos R c (t+1) y ↔ Live E pos R c t y from E.skeleton.other_unchanged own,prev,
          ite_eq_right (fun cond=>own cond.1),ite_eq_right (fun cond=>own cond.1)]

theorem source_alive {R:Finset Nat} {k:Fin E.dates} {t c:Nat} (last:k.val∈E.skeleton.atomOwners R c) (tk:t≤k.val) :
    Live E pos R c t (E.word k) := by
  dsimp only [Live]
  rw [E.project_fixed pos k]
  have own:=E.skeleton.own_alive last
  exact ⟨own.1,k.val,(mem_filter.1 last).1,tk,(mem_filter.1 ((mem_filter.1 last).1)).2,.inl rfl⟩

include pos
theorem centered {R:Finset Nat} (closed:E.skeleton.Closed R) (kept:(E.skeleton.rowsOf R).Nonempty)
    {c l h t:Nat} {k:Fin E.dates} (span:Span E R c l h) (last:k.val∈E.skeleton.atomOwners R c) (tk:t≤k.val) :
    E.skeleton.lowerTail R c (E.word k) l t≤E.word k ∧ E.word k≤E.skeleton.upperTail R c (E.word k) h t :=
  (tail_alive E pos closed kept span last tk (E.present k)).1 (source_alive E pos last tk)

theorem current_at_tail {R:Finset Nat} (closed:E.skeleton.Closed R) (kept:(E.skeleton.rowsOf R).Nonempty)
    {c l h:Nat} {i k:Fin E.dates} (span:Span E R c l h) (last:k.val∈E.skeleton.atomOwners R c) (ik:i≤k) :
    i.val∈E.skeleton.atomOwners R c ↔ E.skeleton.lowerTail R c (E.word k) l i.val≤E.word i ∧
       E.word i≤E.skeleton.upperTail R c (E.word k) h i.val := by
  apply Iff.trans (b:=Live E pos R c i.val (E.word i)) _ (tail_alive E pos closed kept span last (show i.val≤k.val from ik) (E.present i))
  exact ⟨fun own=>source_alive E pos own le_rfl,fun live=>
    mem_filter.2 ⟨retained_row E pos closed live (E.queried_hit i),color_at E pos live⟩⟩

theorem tail_lo_iff {R:Finset Nat} (closed:E.skeleton.Closed R) (kept:(E.skeleton.rowsOf R).Nonempty)
    {c l h:Nat} {i k:Fin E.dates} (span:Span E R c l h) (last:k.val∈E.skeleton.atomOwners R c) (ik:i < k) :
    (i.val∈E.skeleton.atomOwners R c ∧ E.word i<E.word k) ↔
       E.skeleton.lowerTail R c (E.word k) l i.val≤E.word i ∧ E.word i≤E.word k := by
  rw [current_at_tail E pos closed kept span last ik.le]
  have mid:=centered E pos closed kept span last ik.le
  have diff:=E.skeleton.word_injective.ne ik.ne
  change E.word i≠E.word k at diff
  omega

theorem tail_hi_iff {R:Finset Nat} (closed:E.skeleton.Closed R) (kept:(E.skeleton.rowsOf R).Nonempty)
    {c l h:Nat} {i k:Fin E.dates} (span:Span E R c l h) (last:k.val∈E.skeleton.atomOwners R c) (ik:i < k) :
    (i.val∈E.skeleton.atomOwners R c ∧ E.word k<E.word i) ↔
       E.word k≤E.word i ∧ E.word i≤E.skeleton.upperTail R c (E.word k) h i.val := by
  rw [current_at_tail E pos closed kept span last ik.le]
  have mid:=centered E pos closed kept span last ik.le
  have diff:=E.skeleton.word_injective.ne ik.ne
  change E.word i≠E.word k at diff
  omega

theorem tail_lo_names {R:Finset Nat} (closed:E.skeleton.Closed R) (kept:(E.skeleton.rowsOf R).Nonempty)
    {c l h y:Nat} {i k:Fin E.dates} (span:Span E R c l h) (last:k.val∈E.skeleton.atomOwners R c) (ik:i≤k) :
    y∈rowHits E.initial E.word i (E.skeleton.lowerTail R c (E.word k) l i.val) (E.word k) ↔ y∈E.maskNames R c i ∧ y≤E.word k := by
  rw [E.rowHits_iff,E.mask_mem pos closed]
  have mid:=centered E pos closed kept span last (show i.val≤k.val from ik)
  constructor
  · rintro ⟨hit,lo,high⟩
    exact ⟨⟨hit,(tail_alive E pos closed kept span last ik (E.on_initial hit)).2 ⟨lo,high.trans mid.2⟩⟩,high⟩
  · rintro ⟨⟨hit,live⟩,high⟩
    exact ⟨hit,((tail_alive E pos closed kept span last ik (E.on_initial hit)).1 live).1,high⟩

theorem tail_hi_names {R:Finset Nat} (closed:E.skeleton.Closed R) (kept:(E.skeleton.rowsOf R).Nonempty)
    {c l h y:Nat} {i k:Fin E.dates} (span:Span E R c l h) (last:k.val∈E.skeleton.atomOwners R c) (ik:i≤k) :
    y∈rowHits E.initial E.word i (E.word k) (E.skeleton.upperTail R c (E.word k) h i.val) ↔ y∈E.maskNames R c i ∧ E.word k≤y := by
  rw [E.rowHits_iff,E.mask_mem pos closed]
  have mid:=centered E pos closed kept span last (show i.val≤k.val from ik)
  constructor
  · rintro ⟨hit,low,hi⟩
    exact ⟨⟨hit,(tail_alive E pos closed kept span last ik (E.on_initial hit)).2 ⟨mid.1.trans low,hi⟩⟩,low⟩
  · rintro ⟨⟨hit,live⟩,low⟩
    exact ⟨hit,low,((tail_alive E pos closed kept span last ik (E.on_initial hit)).1 live).2⟩

#print axioms tail_alive
#print axioms tail_hi_names
end
end SplayLaminar.Preorder.PartialExecution.Retained
