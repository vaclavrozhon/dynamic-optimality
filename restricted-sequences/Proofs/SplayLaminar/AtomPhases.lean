import SplayLaminar.TailCensus
import SplayLaminar.FirstPhase
import Mathlib.Tactic

namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

/-- In the proper phase, the last foreign visit determines one orientation.
The remaining open terminal phase contains no foreign visits. -/
theorem after_first_owner {C : Nat} (primitive : ArmWord.Summable C) {R : Finset Nat}
    (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty) {c l h : Nat}
    (span : H.AtomInterval (H.forkNames R) c l h) (s k : Fin H.dates)
    (sm : s.val∈H.atomOwners R c) (km : k.val∈H.atomOwners R c) (sk : s≤k) :
    (∑i∈during s.castSucc k.castSucc,H.trueAtomVisits R c i) ≤
      3*((32*C+1)*H.properBudget R c) := by
  let A:=during s.castSucc k.castSucc
  let F:= A.filter (fun i=>¬H.InsideOnly R c i)
  by_cases non : F.Nonempty
  · let u := F.max' non
    have um : u∈F := F.max'_mem non
    obtain ⟨time,bad⟩:=mem_filter.1 um
    obtain ⟨su,uk⟩:=during_mem.1 time
    change s.val ≤ u.val at su
    change u.val < k.val at uk
    apply Classical.byContradiction
    intro fails
    have wit : H.RightWitness R c u.val ∨ H.LeftWitness R c u.val := by
      unfold InsideOnly at bad
      push Not at bad
      obtain ⟨y,vis,live,ne⟩:=bad
      change color _ (H.row u.val).key ≠ c at ne
      rcases lt_or_gt_of_ne ne with smaller|larger
      · exact .inr ⟨⟨y,live,vis⟩,smaller⟩
      · exact .inl ⟨⟨y,live,vis⟩,larger⟩
    have left : (∑i∈during s.castSucc u.succ,H.trueAtomVisits R c i) ≤
        (32*C+1)*H.properBudget R c := by
      rcases wit with rhs|lhs
      · exact H.true_right_phase primitive closed kept span rhs sm s.castSucc u.succ (by exact Nat.le_succ_of_le su) le_rfl le_rfl
      · exact H.true_left_phase primitive closed kept span lhs sm s.castSucc u.succ (by exact Nat.le_succ_of_le su) le_rfl le_rfl
    have right := H.true_tail primitive closed kept span km u.succ k.castSucc (by exact uk) le_rfl (by
      intro i im
      by_contra outside
      obtain ⟨ui,ik⟩:=during_mem.1 im
      change u.val+1 ≤ i.val at ui
      have member : i∈F := mem_filter.2 ⟨during_mem.2 ⟨by change s.val ≤ i.val;omega,ik⟩,outside⟩
      exact (not_le_of_gt (show u < i from ui)) (F.le_max' i member))
    have split : A=during s.castSucc u.succ ∪ during u.succ k.castSucc := by
      ext i
      change i∈during s.castSucc k.castSucc ↔ _
      simp only [mem_union,during_mem,Fin.val_castSucc,Fin.val_succ]
      omega
    have sep : Disjoint (during s.castSucc u.succ) (during u.succ k.castSucc) :=
      disjoint_left.2 (fun i first second=>(during_mem.1 first).2.not_ge (during_mem.1 second).1)
    apply fails
    change (∑i∈A,_) ≤ _
    rw [split,sum_union sep]
    omega
  · have quiet : ∀i∈A,H.InsideOnly R c i:=by
      intro i im
      by_contra bad
      exact non ⟨i,mem_filter.2 ⟨im,bad⟩⟩
    have bound:=H.true_tail primitive closed kept span km s.castSucc k.castSucc
      (by exact sk) le_rfl quiet
    omega

theorem native_atom_linear {C : Nat} (primitive : ArmWord.Summable C) {R : Finset Nat}
    (closed : H.Closed R) (c : Nat) :
    H.atomCost (H.forkNames R) (H.rowsOf R) c ≤
      1024*(C+1)*(H.atomSize (H.forkNames R) c+H.atomDates (H.forkNames R) (H.rowsOf R) c+
      H.atomPartners (H.forkNames R) (H.rowsOf R) c+H.atomHistory (H.forkNames R) (H.rowsOf R) c+
      H.atomRetirements (H.forkNames R) R c) := by
  rw [←H.true_atom_sum]
  let O:=H.atomOwners R c
  by_cases non : O.Nonempty
  · let s : Fin H.dates:=⟨O.min' non,mem_range.1 (mem_filter.1 (mem_filter.1 (O.min'_mem non)).1).1⟩
    let k : Fin H.dates:=⟨O.max' non,mem_range.1 (mem_filter.1 (mem_filter.1 (O.max'_mem non)).1).1⟩
    have sm : s.val∈O := O.min'_mem non
    have km : k.val∈O := O.max'_mem non
    have sk : s ≤ k := O.min'_le _ km
    have kept : (H.rowsOf R).Nonempty:=⟨_,(mem_filter.1 sm).1⟩
    have pos : 0<H.atomSize (H.forkNames R) c := by
      apply card_pos.2
      exact ⟨(H.row s.val).key,mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1
        (request_in (H.row_mem s.isLt))),(mem_filter.1 sm).2⟩⟩
    obtain ⟨lo,hi,span⟩:=H.atom_range pos
    have proper := H.after_first_owner primitive closed kept span s k sm km sk
    have first := H.first_phase closed kept c 0 s.castSucc (Fin.zero_le _) (fun u um=>O.min'_le u um)
    have first' := sum_le_sum (s:=during 0 s.castSucc) (fun i _=>show H.trueAtomVisits R c i≤
      ((H.freshNames i.val).filter (fun y=>color (H.forkNames R) y=c)).card by
        unfold trueAtomVisits;split <;> omega)
    let F := H.trueAtomVisits R c
    let A:=during 0 s.castSucc
    let B:=during s.castSucc k.castSucc
    have sum := calc
      (∑i : Fin H.dates,F i) = ∑i ∈ insert k (A∪B),F i := by
        symm
        apply sum_subset_zero_on_sdiff (subset_univ _)
        · intro i im
          have missing:= (mem_sdiff.1 im).2
          have past : k.val < i.val := by
            by_contra! before
            apply missing
            rcases lt_or_eq_of_le before with before|eq
            · by_cases early : i.val<s.val
              · exact mem_insert_of_mem (mem_union_left _ (during_mem.2 ⟨Nat.zero_le _,early⟩))
              · exact mem_insert_of_mem (mem_union_right _ (during_mem.2 ⟨Nat.le_of_not_gt early,before⟩))
            · exact (Fin.ext eq) ▸ mem_insert_self ..
          exact H.true_atom_zero closed i (fun v vm=>(O.le_max' v vm).trans_lt past)
        · exact fun _ _=>rfl
      _ = F k + (∑i∈A,F i)+(∑i∈B,F i) := by
        have sep : Disjoint A B:=disjoint_left.2 (fun _ a b=>(during_mem.1 a).2.not_ge (during_mem.1 b).1)
        have absent : k∉A∪B:=by
          intro mem
          rcases mem_union.1 mem with a|b
          · exact (during_mem.1 a).2.not_ge sk
          · exact ((during_mem.1 b).2).false
        rw [sum_insert absent,sum_union sep,Nat.add_assoc]
    have center:=H.true_atom_size R c k
    dsimp only [F,A,B] at sum
    rw [sum]
    unfold properBudget at proper
    nlinarith only [proper,first'.trans first,center,
      Nat.zero_le (H.atomSize (H.forkNames R) c),Nat.zero_le (H.atomDates (H.forkNames R) (H.rowsOf R) c),
      Nat.zero_le (H.atomPartners (H.forkNames R) (H.rowsOf R) c),Nat.zero_le (H.atomHistory (H.forkNames R) (H.rowsOf R) c),
      Nat.zero_le (H.atomRetirements (H.forkNames R) R c)]
  · have zero : ∀i : Fin H.dates,H.trueAtomVisits R c i=0:=fun i=>H.true_atom_zero closed i (fun v vm=>False.elim (non ⟨v,vm⟩))
    simp only [zero,sum_const_zero,Nat.zero_le]

#print axioms after_first_owner
#print axioms native_atom_linear
end
end SplayLaminar.Preorder.Execution
