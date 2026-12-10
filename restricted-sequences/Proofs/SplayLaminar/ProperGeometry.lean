module
public import SplayLaminar.LiveSlab
import Mathlib.Tactic

/-! The middle phase of one atom has one exterior orientation until
its last positive exterior access. Every intervening own request
retires exactly a prefix of the still-live original physical names. -/
@[expose] public section
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary Finset Classical
noncomputable section
variable (H : Execution)

theorem alive_succ {R : Finset Nat} {c t y : Nat} (tm : t∈H.rowsOf R) :
    H.Alive R c (t+1) y ↔ H.Alive R c t y ∧ ¬Owns R (H.row t) y := by
  constructor
  · rintro ⟨col,u,um,tu,owner⟩
    refine ⟨⟨col,u,um,(Nat.le_succ _).trans tu,owner⟩,?_⟩
    intro tOwn
    have eq := H.owner_date_unique (mem_range.1 (mem_filter.1 tm).1) (mem_range.1 (mem_filter.1 um).1) tOwn owner
    omega
  · rintro ⟨⟨col,u,um,tu,owner⟩,no⟩
    refine ⟨col,u,um,?_,owner⟩
    apply Nat.succ_le_of_lt (lt_of_le_of_ne tu _)
    rintro rfl
    exact no owner

theorem other_unchanged {R : Finset Nat} {c t y : Nat} (other : t∉H.atomOwners R c) :
    H.Alive R c (t+1) y ↔ H.Alive R c t y := by
  constructor
  · rintro ⟨yc,u,um,tu,h⟩;exact ⟨yc,u,um,(Nat.le_succ _).trans tu,h⟩
  · rintro ⟨yc,u,um,tu,h⟩
    refine ⟨yc,u,um,Nat.succ_le_of_lt (lt_of_le_of_ne tu ?_),h⟩
    rintro rfl
    exact other (mem_filter.2 ⟨um,((H.owned_color (H.row_mem (mem_range.1 (mem_filter.1 um).1)) h).symm.trans yc)⟩)

theorem source_side {t x : Nat} (tm : t<H.dates) (ym : x∈(H.row t).tree) :
    ((x<(H.row t).key ↔ x∈(H.row t).left) ∧ ((H.row t).key<x ↔ x∈(H.row t).right)) := by
  have bst := subtree_ordered (request_branch (H.row_mem tm)) H.inputBST
  have low {z : Nat} (zl : z∈(H.row t).left) := lt_of_IsBST_left _ _ _ bst zl
  have high {z : Nat} (zr : z∈(H.row t).right) := gt_of_IsBST_right _ _ _ bst zr
  constructor
  · refine ⟨fun lt=>?_,low⟩
    rcases mem_node_iff.1 ym with eq|l|r
    · exact False.elim (lt.ne eq)
    · exact l
    · exact False.elim (lt_asymm lt (high r))
  · refine ⟨fun lt=>?_,high⟩
    rcases mem_node_iff.1 ym with eq|l|r
    · exact False.elim (lt.ne eq.symm)
    · exact False.elim (lt_asymm lt (low l))
    · exact r

theorem observed_own_nonfork {R : Finset Nat} {c s u y : Nat}
    (sm : s∈H.atomOwners R c) (su : s<u) (later : H.Alive R c u y) :
    ¬isFork R (H.row s) := by
  rintro fork
  obtain ⟨sr,sc⟩ := mem_filter.1 sm
  have own := (H.marked_here (H.row_mem (mem_range.1 (mem_filter.1 sr).1))).2 fork
  have eq : (H.row s).key=y := by
    rcases lt_trichotomy (H.row s).key y with lt|eq|gt
    · exact False.elim ((color_strict lt (.inl own)).ne (sc.trans later.1.symm))
    · exact eq
    · exact False.elim ((color_strict gt (.inr own)).ne (later.1.trans sc.symm))
  exact H.live_fresh later ⟨s,su,eq⟩

theorem right_continuation {R : Finset Nat} (closed : H.Closed R) {s u c y : Nat}
    (sm : s∈H.atomOwners R c) (su : s<u) (later : H.Alive R c u y) (touch : y∈(H.atDate u).hits)
    (above : c<color (H.forkNames R) (H.row u).key) :
    (∃z∈R,z∈(H.row s).right) ∧ ∀z∈R,z∉(H.row s).left := by
  obtain ⟨sr,sc⟩ := mem_filter.1 sm
  have kept := H.retained_touch closed later touch
  have sub := H.after_own closed sr su (sc ▸ later) touch
  have gt : (H.row s).key<(H.row u).key := by
    by_contra! rev
    have ranks := color_mono (H.forkNames R) rev
    omega
  have branch := ((H.source_side (mem_range.1 (mem_filter.1 sr).1) (sub.key_mem (request_key _))).2).1 gt
  have right : ∃z∈R,z∈(H.row s).right := ⟨_,(mem_filter.1 kept).2,branch⟩
  refine ⟨right,fun z zr zl=>H.observed_own_nonfork sm su later ?_⟩
  exact ⟨(mem_filter.1 sr).2,⟨z,zr,zl⟩,right⟩

theorem single_orientation {R : Finset Nat} (closed : H.Closed R) {s u v c y z : Nat}
    (sm : s∈H.atomOwners R c) (su : s<u) (sv : s<v) (a : H.Alive R c u y) (b : H.Alive R c v z)
    (ua : y∈(H.atDate u).hits) (vb : z∈(H.atDate v).hits)
    (above : c<color (H.forkNames R) (H.row u).key) : c≤color (H.forkNames R) (H.row v).key := by
  obtain ⟨_,noLeft⟩ := H.right_continuation closed sm su a ua above
  obtain ⟨sr,sc⟩ := mem_filter.1 sm
  have sub := H.after_own closed sr sv (sc ▸ b) vb
  have keep := H.retained_touch closed b vb
  have notLeft := noLeft _ (mem_filter.1 keep).2
  have sourceLe := not_lt.1 (fun lt=>notLeft (((H.source_side (mem_range.1 (mem_filter.1 sr).1)
    (sub.key_mem (request_key _))).1).1 lt))
  exact sc ▸ color_mono _ sourceLe

theorem after_min {R : Finset Nat} (closed : H.Closed R) {t c y : Nat} (tm : t∈H.atomOwners R c)
    (right : ∃z∈R,z∈(H.row t).right) (empty : ∀z∈R,z∉(H.row t).left) :
    H.Alive R c (t+1) y ↔ H.Alive R c t y ∧ (H.row t).key<y := by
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
    · exact no ⟨(mem_filter.1 tr).2,.inl eq⟩
    · exact no ⟨(mem_filter.1 tr).2,.inr (.inl ⟨location.1.1 lt,empty⟩)⟩
  · intro lt owner
    rcases owner.2 with eq|⟨l,_⟩|⟨_,vacant⟩
    · exact lt.ne eq.symm
    · exact lt_asymm lt (location.1.2 l)
    · obtain ⟨z,zr,hit⟩ := right
      exact vacant _ zr hit

#print axioms right_continuation
#print axioms single_orientation
#print axioms after_min
end
end SplayLaminar.Preorder.Execution
