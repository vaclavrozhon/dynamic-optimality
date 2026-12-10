module

public import Mathlib

/-! Counting positive slot occurrences in chronological rank order, and
charging their overflow to the earliest actual marked date. -/
@[expose] public section
namespace SplaySlotCount

/-- Nonempty values which halve at each later selected date force an
exponentially large inventory on the first selected date. -/
theorem positive_halving {rows : Finset ℕ} {m : ℕ → ℕ}
    (positive : ∀ a ∈ rows, 1 ≤ m a)
    (half : ∀ a ∈ rows, ∀ b ∈ rows, a < b → 2 * m b ≤ m a)
    (present : rows.Nonempty) : 2^(rows.card-1) ≤ m (rows.min' present) := by
  induction rows using Finset.induction_on_min with
  | empty => simp at present
  | insert a rest lower ih =>
    have new : a ∉ rest := by intro h; exact (lt_irrefl a) (lower a h)
    have first : (insert a rest).min' present = a := by
      apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self a rest))
      have hm := (insert a rest).min'_mem present
      rcases Finset.mem_insert.mp hm with eq|mem
      · omega
      · exact le_of_lt (lower _ mem)
    rw [first,Finset.card_insert_of_notMem new]
    rcases rest.eq_empty_or_nonempty with eq|non
    · subst rest; simpa using positive a (Finset.mem_insert_self _ _)
    · have atFirst := ih (fun b hb => positive b (Finset.mem_insert_of_mem hb))
          (fun b hb c hc => half b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)) non
      have minMem := rest.min'_mem non
      have small := half a (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem minMem)
        (lower _ minMem)
      have size := Finset.card_pos.mpr non
      have exp : rest.card + 1 - 1 = (rest.card - 1) + 1 := by omega
      rw [exp, Nat.pow_succ]
      omega

/-- The discarded first h occurrences incur the whole fixed slot fee;
the remainder has a 2 to the h saving against the first inventory. -/
theorem excess {rows : Finset ℕ} {m : ℕ → ℕ}
    (positive : ∀ a ∈ rows, 1 ≤ m a)
    (half : ∀ a ∈ rows, ∀ b ∈ rows, a < b → 2 * m b ≤ m a)
    (present : rows.Nonempty) (h : ℕ) :
    2^h * (rows.card - h) ≤ m (rows.min' present) := by
  have size := positive_halving positive half present
  by_cases small : rows.card ≤ h
  · simp [Nat.sub_eq_zero_of_le small]
  · set k := rows.card - h - 1
    have split : rows.card = h + k + 1 := by dsimp [k]; omega
    have exp : rows.card - 1 = h+k := by omega
    rw [exp,Nat.pow_add] at size
    have left : rows.card-h = k+1 := by omega
    rw [left]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self : k < 2^k))) size


/-- Column membership allowed to vary with the source row. Summing all
slot invoices over a set of rows charges each actual mark its overlap
multiplicity. -/
theorem row_invoice {σ : Type*} [DecidableEq σ]
    (slots : Finset σ) (rows : Finset ℕ) (marks : ℕ → Finset ℕ)
    (invoice : σ → ℕ → Finset ℕ) (k : ℕ)
    (subset : ∀ a ∈ slots, ∀ s ∈ rows, invoice a s ⊆ marks s)
    (multiplicity : ∀ s ∈ rows, ∀ w ∈ marks s,
        (slots.filter (fun a => w ∈ invoice a s)).card ≤ k) :
    (∑ a ∈ slots, ∑ s ∈ rows, (invoice a s).card) ≤ k * ∑ s ∈ rows, (marks s).card := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  calc
    (∑ a ∈ slots, (invoice a s).card) =
        ∑ a ∈ slots, ∑ w ∈ marks s, if w ∈ invoice a s then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          have eq : ((marks s).filter (fun w => w ∈ invoice a s)) = invoice a s := by
            apply Finset.ext
            intro w
            simp only [Finset.mem_filter]
            exact ⟨And.right,fun hw => ⟨subset a ha s hs hw, hw⟩⟩
          rw [← Finset.sum_filter]
          simp [eq]
    _ = ∑ w ∈ marks s, (slots.filter (fun a => w ∈ invoice a s)).card := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w hw
          rw [← Finset.sum_filter]
          simp
    _ ≤ ∑ _w ∈ marks s, k := Finset.sum_le_sum (multiplicity s hs)
    _ = _ := by simp [Nat.mul_comm]

/-- Only the first actual date of a slot receives an invoice. -/
theorem first_invoice {σ : Type*} [DecidableEq σ] (slots : Finset σ) (rows : Finset ℕ)
    (first : σ → ℕ) (n : σ → ℕ) (marks : ℕ → Finset ℕ)
    (charged : σ → Finset ℕ) (h k : ℕ)
    (bill : ∀ a ∈ slots, 2^h * (n a-h) ≤ (charged a).card)
    (occurs : ∀ a ∈ slots, first a ∈ rows)
    (within : ∀ a ∈ slots, charged a ⊆ marks (first a))
    (overlap : ∀ s ∈ rows, ∀ w ∈ marks s,
      (slots.filter (fun a => first a = s ∧ w ∈ charged a)).card ≤ k) :
    2^h * (∑ a ∈ slots, n a - h * slots.card) ≤ k * ∑ s ∈ rows, (marks s).card := by
  classical
  let fee (a : σ) (s : ℕ) := if first a = s then charged a else ∅
  have rhs := row_invoice slots rows marks fee k (by
    intro a ha s _ w hw
    by_cases eq : first a = s
    · simpa [← eq] using within a ha (by simpa [fee,eq] using hw)
    · simp [fee,eq] at hw) (by
    intro s hs w hw
    have eq : slots.filter (fun a => w ∈ fee a s) =
        slots.filter (fun a => first a=s ∧ w∈charged a) := by
      ext a
      by_cases b : first a=s <;> simp [fee,b]
    rw [eq]
    exact overlap s hs w hw)
  have collapse : ∀ a ∈ slots, (∑ s ∈ rows, (fee a s).card) = (charged a).card := by
    intro a ha
    rw [Finset.sum_eq_single (first a)]
    · simp [fee]
    · intro b _ ne
      simp [fee,Ne.symm ne]
    · intro h
      exact (h (occurs a ha)).elim
  have total : (∑ a ∈ slots, n a) ≤ h*slots.card + ∑ a ∈ slots, (n a-h) := by
    calc
      _ ≤ ∑ a ∈ slots, (h+(n a-h)) := Finset.sum_le_sum (fun a _ => by omega)
      _ = _ := by simp [Finset.sum_add_distrib,Nat.mul_comm]
  calc
    _ ≤ 2^h * ∑ a ∈ slots, (n a-h) := Nat.mul_le_mul_left _ (by omega)
    _ = ∑ a ∈ slots, 2^h * (n a-h) := Finset.mul_sum ..
    _ ≤ ∑ a ∈ slots, (charged a).card := Finset.sum_le_sum bill
    _ = ∑ a ∈ slots, ∑ s ∈ rows, (fee a s).card := Finset.sum_congr rfl (fun a ha => (collapse a ha).symm)
    _ ≤ _ := rhs

end SplaySlotCount
