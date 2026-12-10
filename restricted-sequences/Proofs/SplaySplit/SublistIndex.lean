import Mathlib

/-! A sublist retains its original increasing dates. This elementary
index map will identify literal branch rows with their global rows. -/
namespace SplaySplit

theorem sublist_indices {α : Type} {xs ys : List α} (sub : xs.Sublist ys) :
    ∃ date : Fin xs.length → Fin ys.length, StrictMono date ∧
      ∀ i, xs.get i = ys.get (date i) := by
  induction sub with
  | slnil =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i _ _
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | @cons xs ys a sub ih =>
    obtain ⟨date, mono, equal⟩ := ih
    refine ⟨fun i => (date i).succ, ?_, ?_⟩
    · intro i j ij
      exact Fin.succ_lt_succ_iff.2 (mono ij)
    · intro i
      exact equal i
  | @cons_cons xs ys a sub ih =>
    obtain ⟨date, mono, equal⟩ := ih
    let full : Fin (xs.length + 1) → Fin (ys.length + 1) :=
      Fin.cons 0 (fun i => (date i).succ)
    refine ⟨full, ?_, ?_⟩
    · intro i j ij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ ij).elim
        | succ j => exact Nat.succ_pos _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ ij).elim
        | succ j =>
          exact Fin.succ_lt_succ_iff.2 (mono (Fin.succ_lt_succ_iff.1 ij))
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact equal i

theorem ofFn_sublist_indices {α : Type} {m n : Nat} (small : Fin m → α) (large : Fin n → α)
    (sub : (List.ofFn small).Sublist (List.ofFn large)) :
    ∃ date : Fin m → Fin n, StrictMono date ∧ ∀ i, small i = large (date i) := by
  obtain ⟨old, mono, equal⟩ := sublist_indices sub
  let input : Fin m → Fin (List.ofFn small).length :=
    fun i => ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  let output : Fin (List.ofFn large).length → Fin n :=
    fun i => ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  let date := output ∘ old ∘ input
  have im : StrictMono input := fun _ _ lt => lt
  have om : StrictMono output := fun _ _ lt => lt
  refine ⟨date, om.comp (mono.comp im), ?_⟩
  intro i
  simpa only [List.get_eq_getElem, List.getElem_ofFn, input, output, date,
    Function.comp_apply] using equal (input i)

end SplaySplit
#print axioms SplaySplit.sublist_indices
#print axioms SplaySplit.ofFn_sublist_indices
