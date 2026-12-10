import SplayLaminar.TailSlab
import Mathlib.Tactic

namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

def InsideOnly (R : Finset Nat) (c : Nat) (i : Fin H.dates) :=
  ∀y∈(H.atDate i.val).hits,H.Alive R c i.val y → color (H.forkNames R) (H.word i)=c

theorem self_visits (i : Fin H.dates) : H.word i∈(H.atDate i.val).hits := by
  rw [H.frame_shape i.isLt]
  exact List.mem_append_right _ List.mem_cons_self

theorem source_diff {R : Finset Nat} {c k : Nat} (km : k∈H.atomOwners R c) (i : Fin H.dates) (ik : i.val<k) :
    H.word i≠(H.row k).key := by
  have valid := mem_range.1 (mem_filter.1 (mem_filter.1 km).1).1
  exact fun eq=>ik.ne (H.row_injective i.isLt valid eq)

theorem tail_min_iff {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val<k) :
    (i.val∈H.atomOwners R c ∧ H.word i < (H.row k).key) ↔
      H.lowerTail R c (H.row k).key l i.val ≤ H.word i ∧ H.word i ≤ (H.row k).key := by
  have self:=H.self_visits i
  have loc:=H.tail_live closed kept span km ik.le (H.on_input i.isLt self)
  have pivot:=H.center_live closed kept span km ik.le
  constructor
  · rintro ⟨own,lt⟩;exact ⟨((loc.1 (H.own_alive own)).1),lt.le⟩
  · rintro ⟨lower,before⟩
    have alive:=loc.2 ⟨lower,before.trans pivot.2⟩
    exact ⟨mem_filter.2 ⟨H.retained_touch closed alive self,alive.1⟩,lt_of_le_of_ne before (H.source_diff km i ik)⟩

theorem tail_max_iff {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val<k) :
    (i.val∈H.atomOwners R c ∧ (H.row k).key < H.word i) ↔
      (H.row k).key ≤ H.word i ∧ H.word i ≤ H.upperTail R c (H.row k).key h i.val := by
  have self:=H.self_visits i
  have loc:=H.tail_live closed kept span km ik.le (H.on_input i.isLt self)
  have pivot:=H.center_live closed kept span km ik.le
  constructor
  · rintro ⟨own,lt⟩;exact ⟨lt.le,(loc.1 (H.own_alive own)).2⟩
  · rintro ⟨before,upper⟩
    have alive:=loc.2 ⟨pivot.1.trans before,upper⟩
    exact ⟨mem_filter.2 ⟨H.retained_touch closed alive self,alive.1⟩,lt_of_le_of_ne before (H.source_diff km i ik).symm⟩

theorem tail_low_quiet {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val<k) (inner : H.InsideOnly R c i)
    (small : H.word i < H.lowerTail R c (H.row k).key l i.val) :
    rowHits H.initial H.word i (H.lowerTail R c (H.row k).key l i.val) (H.row k).key=[] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro y hit
  obtain ⟨raw,live,_⟩ := (H.left_tail_hit closed kept span km i ik.le).1 hit
  have own : i.val∈H.atomOwners R c := mem_filter.2 ⟨H.retained_touch closed live raw,inner y raw live⟩
  have valid:=(H.tail_live closed kept span km ik.le (H.on_input i.isLt (H.self_visits i))).1 (H.own_alive own)
  exact small.not_ge valid.1

theorem tail_high_quiet {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val<k) (inner : H.InsideOnly R c i)
    (high : H.upperTail R c (H.row k).key h i.val < H.word i) :
    rowHits H.initial H.word i (H.row k).key (H.upperTail R c (H.row k).key h i.val)=[] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro y hit
  obtain ⟨raw,live,_⟩ := (H.right_tail_hit closed kept span km i ik.le).1 hit
  have own : i.val∈H.atomOwners R c := mem_filter.2 ⟨H.retained_touch closed live raw,inner y raw live⟩
  have valid:=(H.tail_live closed kept span km ik.le (H.on_input i.isLt (H.self_visits i))).1 (H.own_alive own)
  exact high.not_ge valid.2

theorem tail_min_stable {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val<k) (out : H.word i < H.lowerTail R c (H.row k).key l i.val ∨ (H.row k).key < H.word i) :
    H.lowerTail R c (H.row k).key l (i.val+1)=H.lowerTail R c (H.row k).key l i.val := by
  apply (H.lower_tail_succ ..).trans (ite_eq_right ?_)
  intro cond
  have bounds := (H.tail_min_iff closed kept span km i ik).1 cond
  omega

theorem tail_max_stable {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val<k) (out : H.word i < (H.row k).key ∨ H.upperTail R c (H.row k).key h i.val < H.word i) :
    H.upperTail R c (H.row k).key h (i.val+1)=H.upperTail R c (H.row k).key h i.val := by
  apply (H.upper_tail_succ ..).trans (ite_eq_right ?_)
  intro cond
  have bounds := (H.tail_max_iff closed kept span km i ik).1 cond
  omega

theorem tail_min_data {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val<k) (inner : H.lowerTail R c (H.row k).key l i.val ≤ H.word i ∧ H.word i ≤ (H.row k).key) :
    H.lowerTail R c (H.row k).key l (i.val+1)=H.word i+1 ∧ ∀z∈R,z∉(H.row i.val).left := by
  obtain cond := (H.tail_min_iff closed kept span km i ik).2 inner
  refine ⟨(H.lower_tail_succ ..).trans ((ite_eq_left cond).trans (max_eq_right (inner.1.trans (Nat.le_succ _)))),?_⟩
  rcases H.tail_turn closed cond.1 km ik with ⟨_,_,no⟩|⟨op,_⟩
  · exact no
  · exact False.elim (lt_asymm cond.2 op)

theorem tail_max_data {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val<k) (inner : (H.row k).key ≤ H.word i ∧ H.word i ≤ H.upperTail R c (H.row k).key h i.val) :
    H.upperTail R c (H.row k).key h (i.val+1)=H.word i-1 ∧ ∀z∈R,z∉(H.row i.val).right := by
  obtain cond := (H.tail_max_iff closed kept span km i ik).2 inner
  refine ⟨(H.upper_tail_succ ..).trans ((ite_eq_left cond).trans (min_eq_right ((Nat.sub_le ..).trans inner.2))),?_⟩
  rcases H.tail_turn closed cond.1 km ik with ⟨op,_⟩|⟨_,_,no⟩
  · exact False.elim (lt_asymm cond.2 op)
  · exact no

theorem tail_owner_tax (R : Finset Nat) (c : Nat) (i : Fin H.dates) (yes : i.val∈H.atomOwners R c) :
    H.ownTax R i.val=(if i.val∈H.atomOwners R c then H.ownTax R i.val else 0) := (ite_eq_left yes).symm

#print axioms tail_min_data
#print axioms tail_max_data
end
end SplayLaminar.Preorder.Execution
