import SplayLaminar.LowTail
import SplayLaminar.UpperTailCost
import SplayLaminar.LeftCost
import Mathlib.Tactic

namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

theorem true_tail_count {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (i : Fin H.dates) (ik : i.val ≤ k) :
    H.trueAtomVisits R c i ≤
      (rowHits H.initial H.word i (H.lowerTail R c (H.row k).key l i.val) (H.row k).key).length+
      (rowHits H.initial H.word i (H.row k).key (H.upperTail R c (H.row k).key h i.val)).length := by
  let L := rowHits H.initial H.word i (H.lowerTail R c (H.row k).key l i.val) (H.row k).key
  let U := rowHits H.initial H.word i (H.row k).key (H.upperTail R c (H.row k).key h i.val)
  by_cases m : i.val∈H.rowsOf R
  · rw [trueAtomVisits,ite_eq_left m]
    apply (card_le_card (t:=L.toFinset ∪ U.toFinset) ?_).trans
    · exact (card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le L) (List.toFinset_card_le U))
    intro y hy
    obtain ⟨f,col⟩:=mem_filter.1 hy
    have visit:=((H.mem_fresh i.isLt).1 f).1
    have live := (H.current_atom closed m col visit).2 f
    rcases le_total y (H.row k).key with lo|hi
    · exact mem_union_left _ (List.mem_toFinset.2 ((H.left_tail_hit closed kept span km i ik).2 ⟨visit,live,lo⟩))
    · exact mem_union_right _ (List.mem_toFinset.2 ((H.right_tail_hit closed kept span km i ik).2 ⟨visit,live,hi⟩))
  · simp [trueAtomVisits,m]

theorem true_tail {C : Nat} (primitive : ArmWord.Summable C) {R : Finset Nat} (closed : H.Closed R)
    (kept : (H.rowsOf R).Nonempty) {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h)
    (km : k∈H.atomOwners R c) (a b : Fin (H.dates+1)) (ab : a≤b) (bk : b.val≤k)
    (inside : ∀i∈during a b,H.InsideOnly R c i) :
    (∑i∈during a b,H.trueAtomVisits R c i) ≤ 2*((32*C+1)*H.properBudget R c) := by
  have split := sum_le_sum (s:=during a b) (fun i im=>H.true_tail_count closed kept span km i
    ((during_mem.1 im).2.le.trans bk))
  rw [sum_add_distrib] at split
  have L:=H.true_low_tail primitive closed kept span km a b ab bk inside
  have U:=H.true_high_tail primitive closed kept span km a b ab bk inside
  omega

theorem true_atom_size (R : Finset Nat) (c : Nat) (i : Fin H.dates) :
    H.trueAtomVisits R c i ≤ H.atomSize (H.forkNames R) c := by
  unfold trueAtomVisits
  split
  · apply card_le_card
    intro y hy
    obtain ⟨f,col⟩:=mem_filter.1 hy
    exact mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1
      (H.on_input i.isLt ((H.mem_fresh i.isLt).1 f).1)),col⟩
  · exact Nat.zero_le _

theorem true_atom_zero {R : Finset Nat} (closed : H.Closed R) {c : Nat} (i : Fin H.dates)
    (past : ∀v∈H.atomOwners R c, v < i.val) : H.trueAtomVisits R c i=0 := by
  unfold trueAtomVisits
  split
  next m =>
    apply card_eq_zero.2
    apply eq_empty_iff_forall_notMem.2
    intro y hy
    obtain ⟨f,col⟩:=mem_filter.1 hy
    have visit:=((H.mem_fresh i.isLt).1 f).1
    obtain ⟨_,v,vm,iv,owner⟩:=(H.current_atom closed m col visit).2 f
    have on := H.owned_color (H.row_mem (mem_range.1 (mem_filter.1 vm).1)) owner
    have own : v∈H.atomOwners R c:=mem_filter.2 ⟨vm,by rw [←col];exact on.symm⟩
    exact (past v own).not_ge iv
  next => rfl

theorem true_atom_sum (R : Finset Nat) (c : Nat) :
    (∑i : Fin H.dates,H.trueAtomVisits R c i)=H.atomCost (H.forkNames R) (H.rowsOf R) c := by
  unfold trueAtomVisits atomCost
  let f : Nat→Nat := fun t=>if t∈H.rowsOf R then ((H.freshNames t).filter (fun y=>color (H.forkNames R) y=c)).card else 0
  rw [Fin.sum_univ_eq_sum_range f H.dates]
  dsimp only [f]
  rw [←sum_filter]
  congr 1
  exact filter_mem_eq_inter.trans (inter_eq_right.2 (filter_subset _ _))

#print axioms true_tail
#print axioms true_atom_sum
end
end SplayLaminar.Preorder.Execution
