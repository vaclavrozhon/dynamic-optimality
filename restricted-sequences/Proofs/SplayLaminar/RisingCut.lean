import SplayLaminar.FirstPhase
import Mathlib.Tactic

/-! The rising cutoff in the proper phase is computed from the genuine
owner dates.  While a positive exterior date to the right is still
pending, this cutoff selects exactly the actual unretired atom names. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

def risingCut (R : Finset Nat) (c base t : Nat) : Nat :=
  Nat.rec base (fun j prior=>if j∈H.atomOwners R c then max prior ((H.row j).key+1) else prior) t

theorem rising_succ (R : Finset Nat) (c base t : Nat) :
    H.risingCut R c base (t+1)=(if t∈H.atomOwners R c then max (H.risingCut R c base t) ((H.row t).key+1) else H.risingCut R c base t) := rfl

theorem base_le_cut (R : Finset Nat) (c base t : Nat) : base≤H.risingCut R c base t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [H.rising_succ];split;exact ih.trans (le_max_left ..);exact ih

structure RightWitness (R : Finset Nat) (c u : Nat) : Prop where
  target : ∃z,H.Alive R c u z ∧ z∈(H.atDate u).hits
  above : c<color (H.forkNames R) (H.row u).key

theorem next_right {R : Finset Nat} (closed : H.Closed R) {c u t : Nat} (endpt : H.RightWitness R c u)
    (own : t∈H.atomOwners R c) (tu : t≤u) :
    (∃z∈R,z∈(H.row t).right) ∧ ∀z∈R,z∉(H.row t).left := by
  obtain ⟨z,alive,touch⟩ := endpt.target
  have lt : t<u := lt_of_le_of_ne tu (by rintro rfl; exact endpt.above.ne' (mem_filter.1 own).2)
  exact H.right_continuation closed own lt alive touch endpt.above

theorem rising_live {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u t : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.RightWitness R c u)
    (before : t≤u+1) {x : Nat} (present : x∈H.input) :
    H.Alive R c t x ↔ H.risingCut R c l t≤x ∧ x≤h := by
  induction t with
  | zero =>
    change _ ↔ l≤x ∧ x≤h
    constructor
    · intro live;exact (span.2 _ present).2 live.1
    · intro range
      exact H.before_first_own closed kept (fun _ _=>Nat.zero_le _) present ((span.2 _ present).1 range)
  | succ t ih =>
    have tu : t≤u := by omega
    have prev := ih (by omega)
    by_cases own : t∈H.atomOwners R c
    · obtain ⟨right,left⟩ := H.next_right closed endpt own tu
      rw [H.after_min closed own right left,prev,H.rising_succ,ite_eq_left own]
      omega
    · rw [H.other_unchanged own,prev,H.rising_succ,ite_eq_right own]

theorem own_at_cut {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u t : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.RightWitness R c u) (time : t≤u)
    (owns : t∈H.atomOwners R c) : H.risingCut R c l t≤(H.row t).key ∧ (H.row t).key≤h := by
  obtain ⟨keptRow,same⟩ := mem_filter.1 owns
  have alive : H.Alive R c t (H.row t).key := ⟨same,t,keptRow,le_rfl,(mem_filter.1 keptRow).2,.inl rfl⟩
  exact (H.rising_live closed kept span endpt (time.trans (Nat.le_succ _))
    (request_in (H.row_mem (mem_range.1 (mem_filter.1 keptRow).1)))).1 alive

theorem proper_range_hit {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.RightWitness R c u)
    (i : Fin H.dates) (iu : i.val≤u) {y : Nat} :
    y∈rowHits H.initial H.word i (H.risingCut R c l i.val) h ↔ y∈(H.atDate i.val).hits ∧ H.Alive R c i.val y := by
  rw [H.row_hits_native,List.mem_filter]
  simp only [inRange,decide_eq_true_eq]
  exact and_congr_right (fun vis=>(H.rising_live closed kept span endpt (iu.trans (Nat.le_succ _)) (H.on_input i.isLt vis)).symm)

theorem proper_outside_left {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h s u : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.RightWitness R c u)
    (start : s∈H.atomOwners R c) (i : Fin H.dates) (si : s ≤ i.val) (iu : i.val≤u)
    (below : H.word i<H.risingCut R c l i.val) :
    rowHits H.initial H.word i (H.risingCut R c l i.val) h=[] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro y hit
  obtain ⟨visit,live⟩ := (H.proper_range_hit closed kept span endpt i iu).1 hit
  have keptRow := H.retained_touch closed live visit
  have neq : i.val∉H.atomOwners R c := fun own=>not_lt_of_ge (H.own_at_cut closed kept span endpt iu own).1 below
  have lt : s < i.val := lt_of_le_of_ne si (fun eq=>neq (eq ▸ start))
  have zu := endpt.target.choose_spec
  have greater := H.single_orientation closed start ((lt.trans_le iu)) lt zu.1 live zu.2 visit endpt.above
  have distinct : color (H.forkNames R) (H.word i)≠c := fun eq=>neq (mem_filter.2 ⟨keptRow,eq⟩)
  have yLow := ((H.rising_live closed kept span endpt (iu.trans (Nat.le_succ _)) (H.on_input i.isLt visit)).1 live).1
  have ordered := color_mono (H.forkNames R) (below.le.trans yLow)
  have yc := live.1
  exact distinct (le_antisymm (ordered.trans_eq yc) greater)

#print axioms rising_live
#print axioms proper_outside_left
end
end SplayLaminar.Preorder.Execution
