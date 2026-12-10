import SplayLaminar.NativeReceipts
import SplayLaminar.OwnMinimum
import Mathlib.Tactic

namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

def AtomInterval (D : Finset Nat) (c lo hi : Nat) :=
  lo≤hi ∧ ∀x∈H.input,lo≤x ∧ x≤hi ↔ color D x=c

theorem atom_range {D : Finset Nat} {c : Nat} (positive : 0<H.atomSize D c) :
    ∃lo hi,H.AtomInterval D c lo hi := by
  let A := H.allNames.filter (fun x=>color D x=c)
  have nonempty : A.Nonempty := card_pos.1 positive
  let lo := A.min' nonempty
  let hi := A.max' nonempty
  have largest := A.max'_mem nonempty
  have base := (mem_filter.1 (A.min'_mem nonempty)).2
  have top := (mem_filter.1 largest).2
  refine ⟨lo,hi,A.min'_le _ largest,fun x xm=>?_⟩
  constructor
  · rintro ⟨lx,xh⟩
    exact le_antisymm ((color_mono D xh).trans_eq top) (base ▸ color_mono D lx)
  · intro col
    have member : x∈A := mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 xm),col⟩
    exact ⟨A.min'_le _ member,A.le_max' _ member⟩

theorem interval_mass {D : Finset Nat} {c lo hi : Nat} (span : H.AtomInterval D c lo hi) :
    (H.initial.toKeyList.filter (inRange lo hi)).length=H.atomSize D c := by
  have distinct := ((IsBST_iff_toKeyList_sorted _).1 H.initialBST).imp (fun h=>Nat.ne_of_lt h)
  rw [←List.toFinset_card_of_nodup (distinct.filter _)]
  apply congrArg Finset.card
  ext x
  simp only [List.mem_toFinset,List.mem_filter,mem_filter,inRange,decide_eq_true_eq,allNames]
  constructor
  · rintro ⟨original,bounds⟩
    have xm := (H.same x).1 (mem_iff_mem_toKeyList.2 original)
    exact ⟨mem_iff_mem_toKeyList.1 xm,(span.2 x xm).1 bounds⟩
  · rintro ⟨inside,cold⟩
    have xm := mem_iff_mem_toKeyList.2 inside
    exact ⟨mem_iff_mem_toKeyList.1 ((H.same x).2 xm),(span.2 x xm).2 cold⟩

theorem before_first_own {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c t : Nat} (first : ∀u∈H.atomOwners R c,t≤u) {y : Nat}
    (onInput : y∈H.input) (col : color (H.forkNames R) y=c) : H.Alive R c t y := by
  obtain ⟨u,um,h⟩ := H.has_owner closed kept onInput
  have eq := (H.owned_color (H.row_mem (mem_range.1 (mem_filter.1 um).1)) h).symm.trans col
  exact ⟨col,u,um,first _ (mem_filter.2 ⟨um,eq⟩),h⟩

theorem range_hit {D : Finset Nat} {c lo hi : Nat} (span : H.AtomInterval D c lo hi) (i : Fin H.dates) (y : Nat) :
    y∈rowHits H.initial H.word i lo hi ↔ y∈(H.atDate i.val).hits ∧ color D y=c := by
  rw [H.row_hits_native,List.mem_filter]
  simp only [inRange,decide_eq_true_eq]
  exact and_congr_right (fun visit=>span.2 y (H.on_input i.isLt visit))

theorem first_live_support {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c lo hi : Nat} (span : H.AtomInterval (H.forkNames R) c lo hi) (i : Fin H.dates)
    (first : ∀u∈H.atomOwners R c,i.val≤u) {y : Nat} (hit : y∈rowHits H.initial H.word i lo hi) :
    i.val∈H.rowsOf R ∧ H.Alive R c i.val y := by
  obtain ⟨vis,col⟩ := (H.range_hit span i y).1 hit
  have live := H.before_first_own closed kept first (H.on_input i.isLt vis) col
  exact ⟨H.retained_touch closed live vis,live⟩

theorem virgin_before {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c lo hi : Nat} (span : H.AtomInterval (H.forkNames R) c lo hi) (i : Fin H.dates)
    (first : ∀u∈H.atomOwners R c,i.val<u) : H.word i<lo ∨ hi<H.word i := by
  by_contra! inside
  have source : H.word i∈(H.atDate i.val).hits := by
    rw [H.frame_shape i.isLt]
    exact List.mem_append_right _ List.mem_cons_self
  have col := (span.2 _ (H.on_input i.isLt source)).1 inside
  have inR := (H.first_live_support closed kept span i (fun _ m=>(first _ m).le)
    ((H.range_hit span i _).2 ⟨source,col⟩)).1
  exact (lt_irrefl i.val) (first _ (mem_filter.2 ⟨inR,col⟩))

theorem initial_volume {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c lo hi : Nat} (span : H.AtomInterval (H.forkNames R) c lo hi) (i : Fin H.dates)
    (first : ∀u∈H.atomOwners R c,i.val≤u) :
    (rowHits H.initial H.word i lo hi).length=
      ((H.freshNames i.val).filter (fun x=>color (H.forkNames R) x=c)).card := by
  have unique : (rowHits H.initial H.word i lo hi).Nodup := by
    rw [H.row_hits_native]
    exact (SplayLaminar.Preorder.hits_nodup _ (H.native_bst i.isLt) _).filter _
  rw [←List.toFinset_card_of_nodup unique]
  apply congrArg Finset.card
  ext y
  rw [List.mem_toFinset,mem_filter,H.mem_fresh i.isLt,H.range_hit span]
  constructor
  · rintro ⟨visit,col⟩
    have live := H.before_first_own closed kept first (H.on_input i.isLt visit) col
    exact ⟨⟨visit,(H.fresh_iff i.isLt visit).1 (H.live_fresh live)⟩,col⟩
  · rintro ⟨⟨visit,_⟩,col⟩;exact ⟨visit,col⟩

#print axioms atom_range
#print axioms virgin_before
#print axioms initial_volume
end
end SplayLaminar.Preorder.Execution
