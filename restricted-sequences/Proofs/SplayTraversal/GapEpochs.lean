import SplayTraversal.PartialCuts
import SplayTraversal.GapPotential
import Mathlib.Tactic

/-! Initial and inherited gap-path credits for every distinct partial
preorder, without requiring a query of every physical dictionary key. -/
namespace SplayTraversal.Physical.Gap
open SplayTree BinaryTree SplayOrdinary Finset Classical
noncomputable section
variable {m : Nat}

private theorem all_low_zero {T : BinaryTree Nat} (b : Nat) (low : ∀z∈T,z < b) :
    alternations b false T=0 := by
  induction T with
  | nil => rfl
  | node k l r _ ir =>
    simp [alternations,low k .here,ir (fun v vm=>low v (.right vm))]

private theorem divided {T R : BinaryTree Nat} {b : Nat} (bst : T.IsBST) (whole : WholeSubtree R T)
    (high : High b R) (covers : ∀z∈T,b≤z→z∈R) :
    alternations b false T≤1 := by
  induction whole with
  | root => have := change_input b R false true;rw [high_zero high] at this;exact this
  | @left k l r sub _ =>
    have small : k < b := lt_of_not_ge (fun hk=>(lt_irrefl k)
      (lt_of_IsBST_left _ _ _ bst (sub.key_mem (covers k .here hk))))
    have low (v : Nat) (vm : v∈r) : v < b := lt_of_not_ge (fun hv=>lt_asymm
      (lt_of_IsBST_left _ _ _ bst (sub.key_mem (covers v (.right vm) hv))) (gt_of_IsBST_right _ _ _ bst vm))
    simp [alternations,small,all_low_zero b low]
  | @right k l r sub ir =>
    have small : k < b := lt_of_not_ge (fun hk=>(lt_irrefl k)
      (gt_of_IsBST_right _ _ _ bst (sub.key_mem (covers k .here hk))))
    simpa [alternations,small] using ir (IsBST_right_of_IsBST bst) (fun v vm=>covers v (.right vm))

theorem startup {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (distinct : Function.Injective w) (i : Fin m)
    (first : ∀j : Fin m,j < i → boundary w j < boundary w i) :
    alternations (boundary w i) true (splaySeq T w i.castSucc)≤2 := by
  by_cases pos : 0 < boundary w i
  · obtain ⟨R,loc,high,cover⟩:=change_subtree w bst has distinct i pos first
    exact (change_input _ _ true false).trans (Nat.add_le_add_right
      (divided (seq_bst bst w i.castSucc) loc high cover) 1)
  · have eq : boundary w i=0 := by omega
    rw [eq,high_zero (fun k _=>Nat.zero_le k)];omega

theorem variable_mixed {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (avoid : Avoid231 w) (distinct : Function.Injective w) (C : Nat)
    (step : ∀i : Fin m, mixed (boundary w i) (descend (splaySeq T w i.castSucc) (w i)).2+
      alternations (boundary w i) true (splaySeq T w i.succ) ≤
        alternations (boundary w i) true (splaySeq T w i.castSucc)+C) :
    ∑i : Fin m,mixed (boundary w i) (descend (splaySeq T w i.castSucc) (w i)).2 ≤ (C+2)*m := by
  let V := fun t : Fin (m+1)=>if valid : t.val < m then
    alternations (boundary w ⟨t.val,valid⟩) true (splaySeq T w t) else 0
  have entry (i : Fin m) : V i.castSucc = alternations (boundary w i) true (splaySeq T w i.castSucc) := by
    simp only [V,Fin.val_castSucc,dite_eq_left i.isLt]
  have zero : V 0=0 := by
    dsimp only [V]
    split
    next valid =>
      have front : boundary w ⟨0,valid⟩=0 := by
        apply Nat.le_zero.1;apply Finset.sup_le
        intro v hv
        have lt := mem_Iio.1 hv
        exact (Nat.not_lt_zero v.val lt).elim
      change alternations (boundary w ⟨0,valid⟩) true (splaySeq T w 0)=0
      rw [front,high_zero (fun x _=>Nat.zero_le x)]
    next => rfl
  have row (i : Fin m) : mixed (boundary w i) (descend (splaySeq T w i.castSucc) (w i)).2+V i.succ ≤ V i.castSucc+(C+2) := by
    rw [entry]
    have bill:=step i
    by_cases valid : i.val+1 < m
    · let j : Fin m := ⟨i.val+1,valid⟩
      have eq : j.castSucc=i.succ := rfl
      have now : V i.succ=alternations (boundary w j) true (splaySeq T w i.succ) := eq ▸ entry j
      rw [now]
      have climb := boundary_mono w avoid distinct (show i ≤ j from Nat.le_succ _)
      rcases eq_or_lt_of_le climb with same|change
      · rw [←same];omega
      · have initial := startup w bst has distinct j (fun h hj=>
          (boundary_mono w avoid distinct (show h ≤ i from Nat.le_of_lt_succ hj)).trans_lt change)
        rw [eq] at initial
        omega
    · have done' : V i.succ=0 := by simp only [V,Fin.val_succ,dite_eq_right valid]
      rw [done'];omega
  have total:=sum_le_sum (s:=univ) (fun i _=>row i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  have tel:=(Fin.sum_univ_castSucc V).symm.trans (Fin.sum_univ_succ V)
  rw [zero] at tel
  rw [Nat.mul_comm (C+2) m]
  omega

#print axioms variable_mixed
end
end SplayTraversal.Physical.Gap
