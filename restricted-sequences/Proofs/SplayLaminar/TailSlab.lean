import SplayLaminar.LeftCut
import SplayLaminar.ProperCensus
import Mathlib.Tactic

/-! A retained owner still pending at date k separates the surviving
atom into a minimum arm and a maximum arm, in the original ranks.
Its own key remains in both closed arm intervals, including when a
side has emptied. No mirrored-preorder hypothesis is used. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

def lowerTail (R : Finset Nat) (c z l t : Nat) : Nat := Nat.rec l
  (fun j prior=>if j∈H.atomOwners R c ∧ (H.row j).key<z then max prior ((H.row j).key+1) else prior) t

def upperTail (R : Finset Nat) (c z h t : Nat) : Nat := Nat.rec h
  (fun j prior=>if j∈H.atomOwners R c ∧ z<(H.row j).key then min prior ((H.row j).key-1) else prior) t

theorem lower_tail_succ (R : Finset Nat) (c z l t : Nat) : H.lowerTail R c z l (t+1)=
    (if t∈H.atomOwners R c ∧ (H.row t).key<z then max (H.lowerTail R c z l t) ((H.row t).key+1) else H.lowerTail R c z l t) := rfl

theorem upper_tail_succ (R : Finset Nat) (c z h t : Nat) : H.upperTail R c z h (t+1)=
    (if t∈H.atomOwners R c ∧ z<(H.row t).key then min (H.upperTail R c z h t) ((H.row t).key-1) else H.upperTail R c z h t) := rfl

theorem own_alive {R : Finset Nat} {c t : Nat} (own : t∈H.atomOwners R c) : H.Alive R c t (H.row t).key := by
  obtain ⟨keep,col⟩ := mem_filter.1 own
  exact ⟨col,t,keep,le_rfl,(mem_filter.1 keep).2,.inl rfl⟩

theorem tail_turn {R : Finset Nat} (closed : H.Closed R) {c t k : Nat} (tm : t∈H.atomOwners R c)
    (km : k∈H.atomOwners R c) (tk : t<k) :
    (((H.row t).key<(H.row k).key) ∧ (∃z∈R,z∈(H.row t).right) ∧ ∀z∈R,z∉(H.row t).left) ∨
    (((H.row k).key<(H.row t).key) ∧ (∃z∈R,z∈(H.row t).left) ∧ ∀z∈R,z∉(H.row t).right) := by
  obtain ⟨tr,tc⟩ := mem_filter.1 tm
  obtain ⟨kr,kc⟩ := mem_filter.1 km
  have validT := mem_range.1 (mem_filter.1 tr).1
  have validK := mem_range.1 (mem_filter.1 kr).1
  have sub := H.atom_chain closed tr kr tk (tc.trans kc.symm)
  have inc := H.source_side validT (sub.key_mem (request_key _))
  have no := H.observed_own_nonfork tm tk (H.own_alive km)
  have notEqual := fun eq=>(Nat.ne_of_lt tk) (H.row_injective validT validK eq)
  rcases lt_or_gt_of_ne notEqual with lt|gt
  · have right : ∃z∈R,z∈(H.row t).right := ⟨_,(mem_filter.1 kr).2,inc.2.1 lt⟩
    exact .inl ⟨lt,right,fun z zr zl=>no ⟨(mem_filter.1 tr).2,⟨z,zr,zl⟩,right⟩⟩
  · have left : ∃z∈R,z∈(H.row t).left := ⟨_,(mem_filter.1 kr).2,inc.1.1 gt⟩
    exact .inr ⟨gt,left,fun z zr zr'=>no ⟨(mem_filter.1 tr).2,left,⟨z,zr,zr'⟩⟩⟩

theorem tail_live {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k t y : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (tk : t ≤ k) (original : y∈H.input) : H.Alive R c t y ↔
      H.lowerTail R c (H.row k).key l t ≤ y ∧ y ≤ H.upperTail R c (H.row k).key h t := by
  induction t with
  | zero =>
    change _ ↔ l≤y ∧ y≤h
    exact ⟨fun h=>(span.2 _ original).2 h.1,fun h=>H.before_first_own closed kept (fun _ _=>Nat.zero_le _)
      original ((span.2 _ original).1 h)⟩
  | succ t ih =>
    have earlier : t<k := tk
    have prev := ih earlier.le
    rw [H.lower_tail_succ,H.upper_tail_succ]
    by_cases own : t∈H.atomOwners R c
    · rcases H.tail_turn closed own km earlier with ⟨toward,rpos,lvoid⟩|⟨toward,lpos,rvoid⟩
      · rw [H.after_min closed own rpos lvoid,prev,ite_eq_left ⟨own,toward⟩,ite_eq_right (fun cond=>lt_asymm toward cond.2)]
        omega
      · rw [H.after_max closed own lpos rvoid,prev,ite_eq_right (fun cond=>lt_asymm toward cond.2),ite_eq_left ⟨own,toward⟩]
        omega
    · rw [H.other_unchanged own,prev,ite_eq_right (fun h=>own h.1),ite_eq_right (fun h=>own h.1)]

theorem center_live {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k t : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c) (tk : t ≤ k) :
    H.lowerTail R c (H.row k).key l t ≤ (H.row k).key ∧ (H.row k).key ≤ H.upperTail R c (H.row k).key h t := by
  have present := request_in (H.row_mem (mem_range.1 (mem_filter.1 (mem_filter.1 km).1).1))
  exact (H.tail_live closed kept span km tk present).1 (H.alive_earlier tk (H.own_alive km))

theorem left_tail_hit {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val ≤ k) {y : Nat} :
    y∈rowHits H.initial H.word i (H.lowerTail R c (H.row k).key l i.val) (H.row k).key ↔
      y∈(H.atDate i.val).hits ∧ H.Alive R c i.val y ∧ y≤(H.row k).key := by
  rw [H.row_hits_native,List.mem_filter]
  simp only [inRange,decide_eq_true_eq]
  apply and_congr_right
  intro vis
  rw [H.tail_live closed kept span km ik (H.on_input i.isLt vis)]
  have center := H.center_live closed kept span km ik
  omega

theorem right_tail_hit {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val ≤ k) {y : Nat} :
    y∈rowHits H.initial H.word i (H.row k).key (H.upperTail R c (H.row k).key h i.val) ↔
      y∈(H.atDate i.val).hits ∧ H.Alive R c i.val y ∧ (H.row k).key≤y := by
  rw [H.row_hits_native,List.mem_filter]
  simp only [inRange,decide_eq_true_eq]
  apply and_congr_right
  intro vis
  rw [H.tail_live closed kept span km ik (H.on_input i.isLt vis)]
  have center := H.center_live closed kept span km ik
  omega

#print axioms tail_live
#print axioms left_tail_hit
#print axioms right_tail_hit
end
end SplayLaminar.Preorder.Execution
