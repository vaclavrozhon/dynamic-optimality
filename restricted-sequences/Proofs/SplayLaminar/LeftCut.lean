import SplayLaminar.RightPhase
import Mathlib.Tactic

/-! The falling upper cutoff follows genuine owner dates while the atom
still has an exterior observation on its left. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

theorem left_continuation {R : Finset Nat} (closed : H.Closed R) {s u c y : Nat}
    (sm : s∈H.atomOwners R c) (su : s<u) (later : H.Alive R c u y) (touch : y∈(H.atDate u).hits)
    (below : color (H.forkNames R) (H.row u).key<c) :
    (∃z∈R,z∈(H.row s).left) ∧ ∀z∈R,z∉(H.row s).right := by
  obtain ⟨sr,sc⟩ := mem_filter.1 sm
  have kept := H.retained_touch closed later touch
  have sub := H.after_own closed sr su (sc ▸ later) touch
  have lt : (H.row u).key<(H.row s).key := by
    by_contra! rev
    have ranks := color_mono (H.forkNames R) rev
    omega
  have branch := ((H.source_side (mem_range.1 (mem_filter.1 sr).1)
    (sub.key_mem (request_key _))).1).1 lt
  have left : ∃z∈R,z∈(H.row s).left := ⟨_,(mem_filter.1 kept).2,branch⟩
  refine ⟨left,fun z zr zh=>H.observed_own_nonfork sm su later ?_⟩
  exact ⟨(mem_filter.1 sr).2,left,⟨z,zr,zh⟩⟩

theorem single_left_orientation {R : Finset Nat} (closed : H.Closed R) {s u v c y z : Nat}
    (sm : s∈H.atomOwners R c) (su : s<u) (sv : s<v) (a : H.Alive R c u y) (b : H.Alive R c v z)
    (ua : y∈(H.atDate u).hits) (vb : z∈(H.atDate v).hits)
    (below : color (H.forkNames R) (H.row u).key<c) : color (H.forkNames R) (H.row v).key≤c := by
  obtain ⟨_,noRight⟩ := H.left_continuation closed sm su a ua below
  obtain ⟨sr,sc⟩ := mem_filter.1 sm
  have sub := H.after_own closed sr sv (sc ▸ b) vb
  have keep := H.retained_touch closed b vb
  have notRight := noRight _ (mem_filter.1 keep).2
  have sourceLe := not_lt.1 (fun lt=>notRight (((H.source_side (mem_range.1 (mem_filter.1 sr).1)
    (sub.key_mem (request_key _))).2).1 lt))
  exact sc ▸ color_mono _ sourceLe

theorem after_max {R : Finset Nat} (closed : H.Closed R) {t c y : Nat} (tm : t∈H.atomOwners R c)
    (left : ∃z∈R,z∈(H.row t).left) (empty : ∀z∈R,z∉(H.row t).right) :
    H.Alive R c (t+1) y ↔ H.Alive R c t y ∧ y<(H.row t).key := by
  have tr := (mem_filter.1 tm).1
  have valid := mem_range.1 (mem_filter.1 tr).1
  have start := H.slab_at_next closed tm le_rfl (fun _ _ le=>le) (y:=y)
  rw [H.alive_succ tr]
  refine and_congr_right (fun alive=>?_ )
  have location := H.source_side valid ((start.1 alive).2)
  constructor
  · intro no
    apply lt_of_not_ge
    intro le
    rcases le.eq_or_lt with eq|lt
    · exact no ⟨(mem_filter.1 tr).2,.inl eq.symm⟩
    · exact no ⟨(mem_filter.1 tr).2,.inr (.inr ⟨location.2.1 lt,empty⟩)⟩
  · intro lt owner
    rcases owner.2 with eq|⟨_,vacant⟩|⟨r,_⟩
    · exact lt.ne eq
    · obtain ⟨z,zr,hit⟩ := left
      exact vacant _ zr hit
    · exact lt_asymm lt (location.2.2 r)

def fallingCut (R : Finset Nat) (c high t : Nat) : Nat :=
  Nat.rec high (fun j prior=>if j∈H.atomOwners R c then min prior ((H.row j).key-1) else prior) t

theorem falling_succ (R : Finset Nat) (c high t : Nat) :
    H.fallingCut R c high (t+1)=(if t∈H.atomOwners R c then min (H.fallingCut R c high t) ((H.row t).key-1) else H.fallingCut R c high t) := rfl

theorem cut_le_high (R : Finset Nat) (c high t : Nat) : H.fallingCut R c high t≤high := by
  induction t with
  | zero => rfl
  | succ t ih => rw [H.falling_succ];split;exact (min_le_left ..).trans ih;exact ih

structure LeftWitness (R : Finset Nat) (c u : Nat) : Prop where
  target : ∃z,H.Alive R c u z ∧ z∈(H.atDate u).hits
  below : color (H.forkNames R) (H.row u).key<c

theorem next_left {R : Finset Nat} (closed : H.Closed R) {c u t : Nat} (endpt : H.LeftWitness R c u)
    (own : t∈H.atomOwners R c) (tu : t≤u) :
    (∃z∈R,z∈(H.row t).left) ∧ ∀z∈R,z∉(H.row t).right := by
  obtain ⟨z,alive,touch⟩ := endpt.target
  have lt : t<u := lt_of_le_of_ne tu (by rintro rfl; exact endpt.below.ne (mem_filter.1 own).2)
  exact H.left_continuation closed own lt alive touch endpt.below

theorem falling_live {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u t : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.LeftWitness R c u)
    (before : t≤u+1) {x : Nat} (present : x∈H.input) :
    H.Alive R c t x ↔ l≤x ∧ x≤H.fallingCut R c h t := by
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
    · obtain ⟨left,right⟩ := H.next_left closed endpt own tu
      obtain ⟨w,_,wl⟩ := left
      have valid := mem_range.1 (mem_filter.1 (mem_filter.1 own).1).1
      have br := subtree_ordered (request_branch (H.row_mem valid)) H.inputBST
      have pos := lt_of_IsBST_left _ _ _ br wl
      rw [H.after_max closed own (by exact ⟨w,by assumption,wl⟩) right,prev,H.falling_succ,ite_eq_left own]
      omega
    · rw [H.other_unchanged own,prev,H.falling_succ,ite_eq_right own]

theorem own_at_upper {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u t : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.LeftWitness R c u) (time : t≤u)
    (owns : t∈H.atomOwners R c) : l≤(H.row t).key ∧ (H.row t).key≤H.fallingCut R c h t := by
  obtain ⟨keptRow,same⟩ := mem_filter.1 owns
  have alive : H.Alive R c t (H.row t).key := ⟨same,t,keptRow,le_rfl,(mem_filter.1 keptRow).2,.inl rfl⟩
  exact (H.falling_live closed kept span endpt (time.trans (Nat.le_succ _))
    (request_in (H.row_mem (mem_range.1 (mem_filter.1 keptRow).1)))).1 alive

theorem left_range_hit {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.LeftWitness R c u)
    (i : Fin H.dates) (iu : i.val≤u) {y : Nat} :
    y∈rowHits H.initial H.word i l (H.fallingCut R c h i.val) ↔ y∈(H.atDate i.val).hits ∧ H.Alive R c i.val y := by
  rw [H.row_hits_native,List.mem_filter]
  simp only [inRange,decide_eq_true_eq]
  exact and_congr_right (fun vis=>(H.falling_live closed kept span endpt (iu.trans (Nat.le_succ _)) (H.on_input i.isLt vis)).symm)

theorem proper_outside_right {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h s u : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.LeftWitness R c u)
    (start : s∈H.atomOwners R c) (i : Fin H.dates) (si : s ≤ i.val) (iu : i.val≤u)
    (above : H.fallingCut R c h i.val<H.word i) :
    rowHits H.initial H.word i l (H.fallingCut R c h i.val)=[] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro y hit
  obtain ⟨visit,live⟩ := (H.left_range_hit closed kept span endpt i iu).1 hit
  have keptRow := H.retained_touch closed live visit
  have neq : i.val∉H.atomOwners R c := fun own=>not_lt_of_ge (H.own_at_upper closed kept span endpt iu own).2 above
  have lt : s < i.val := lt_of_le_of_ne si (fun eq=>neq (eq ▸ start))
  have zu := endpt.target.choose_spec
  have smaller := H.single_left_orientation closed start (lt.trans_le iu) lt zu.1 live zu.2 visit endpt.below
  have distinct : color (H.forkNames R) (H.word i)≠c := fun eq=>neq (mem_filter.2 ⟨keptRow,eq⟩)
  have yHigh := ((H.falling_live closed kept span endpt (iu.trans (Nat.le_succ _)) (H.on_input i.isLt visit)).1 live).2
  have ordered := color_mono (H.forkNames R) (yHigh.trans above.le)
  exact distinct (le_antisymm smaller (live.1 ▸ ordered))

#print axioms falling_live
#print axioms proper_outside_right
end
end SplayLaminar.Preorder.Execution
