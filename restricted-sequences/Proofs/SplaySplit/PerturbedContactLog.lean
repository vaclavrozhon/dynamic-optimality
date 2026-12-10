import SplaySplit.PerturbedDatedBranch

/-! A global chronological contact log. The last-loss counter equals
the explicit finite set of consecutive-contact receipts, for arbitrary
row states. No component or pattern hypothesis is used in this identity. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

structure Row where
  tree : BinaryTree Nat
  source : Nat
  packing : Packing Nat

namespace Row
def hits (r : Row) : Finset Nat := (visited r.tree r.source).toFinset
def update (r : Row) (flag : Nat → Bool) := paintFlag flag r.packing r.tree r.source
end Row

namespace ContactLog

def flags {n : Nat} (rows : Fin n → Row) (initial : Nat → Bool) : Fin (n + 1) → Nat → Bool :=
  Fin.induction initial (fun i old => (rows i).update old)

@[simp] theorem flags_zero {n : Nat} (rows : Fin n → Row) (initial : Nat → Bool) :
    flags rows initial 0 = initial := by simp [flags]

@[simp] theorem flags_succ {n : Nat} (rows : Fin n → Row) (initial : Nat → Bool) (i : Fin n) :
    flags rows initial i.succ = (rows i).update (flags rows initial i.castSucc) := by simp [flags]

structure Contact {n : Nat} (rows : Fin n → Row) (i j : Fin n) (y : Nat) : Prop where
  lt : i < j
  first : y ∈ (rows i).hits
  second : y ∈ (rows j).hits
  missed : ∀ k : Fin n, i < k → k < j → y ∉ (rows k).hits

theorem history_at {n : Nat} (rows : Fin n → Row) (initial : Nat → Bool)
    (s : Fin (n + 1)) (y : Nat) :
    (flags rows initial s y = initial y ∧ ∀ i : Fin n, i.val < s.val → y ∉ (rows i).hits) ∨
    ∃ i : Fin n, i.val < s.val ∧ y ∈ (rows i).hits ∧
      (∀ k : Fin n, i < k → k.val < s.val → y ∉ (rows k).hits) ∧
      flags rows initial s y = lossBit (rows i).packing y := by
  induction s using Fin.induction with
  | zero => exact .inl ⟨by rw [flags_zero], by intro i old; simpa using old⟩
  | succ k ih =>
    by_cases seen : y ∈ (rows k).hits
    · right
      refine ⟨k, Nat.lt_succ_self _, seen, ?_, ?_⟩
      · intro j kj js
        have later : k.val < j.val := kj
        change j.val < k.val + 1 at js
        omega
      · rw [flags_succ]
        have hit := List.mem_toFinset.1 seen
        simp only [Row.update, paintFlag, ite_eq_left hit]
    · have noHit : y ∉ visited (rows k).tree (rows k).source :=
        fun yes => seen (List.mem_toFinset.2 yes)
      have same : flags rows initial k.succ y = flags rows initial k.castSucc y := by
        rw [flags_succ]
        simp only [Row.update, paintFlag, ite_eq_right noHit]
      rcases ih with ⟨old, missed⟩ | ⟨i, ik, hit, missed, flag⟩
      · left
        refine ⟨same.trans old, ?_⟩
        intro i past
        by_cases eq : i = k
        · exact eq ▸ seen
        · have neq : i.val ≠ k.val := fun value => eq (Fin.ext value)
          exact missed i (by
            change i.val < k.val + 1 at past
            change i.val < k.val
            omega)
      · right
        refine ⟨i, ik.trans (Nat.lt_succ_self _), hit, ?_, same.trans flag⟩
        intro j ij past
        by_cases eq : j = k
        · exact eq ▸ seen
        · have neq : j.val ≠ k.val := fun value => eq (Fin.ext value)
          exact missed j ij (by
            change j.val < k.val + 1 at past
            change j.val < k.val
            omega)

def receipts {n : Nat} (rows : Fin n → Row) (j : Fin n) : Finset Nat :=
  (rows j).hits.filter (fun y => ∃ i : Fin n, Contact rows i j y ∧
    y ∈ (rows i).packing.losses)

theorem receipt_eq_flags {n : Nat} (rows : Fin n → Row) (j : Fin n) :
    receipts rows j = lossVisits (rows j).tree (flags rows (fun _ => false) j.castSucc) (rows j).source := by
  ext y
  simp only [receipts, lossVisits, mem_filter]
  constructor
  · intro ⟨seen, i, next, lost⟩
    refine ⟨seen, ?_⟩
    rcases history_at rows (fun _ => false) j.castSucc y with ⟨_, none⟩ | ⟨k, kj, hit, missed, bit⟩
    · exact (none i next.lt next.first).elim
    · have eq : k = i := by
        rcases lt_trichotomy k i with before | eq | after
        · exact (missed i before next.lt next.first).elim
        · exact eq
        · exact (next.missed k after kj hit).elim
      subst k
      exact bit.trans ((lossBit_true _ _).2 lost)
  · intro ⟨seen, bit⟩
    rcases history_at rows (fun _ => false) j.castSucc y with ⟨initial, _⟩ | ⟨i, ij, hit, missed, flag⟩
    · rw [initial] at bit
      cases bit
    · refine ⟨seen, i, ⟨ij, hit, seen, missed⟩, ?_⟩
      exact (lossBit_true _ _).1 (flag.symm.trans bit)

def sites {n : Nat} (rows : Fin n → Row) : Finset (Sigma (fun _ : Fin n => Nat)) :=
  univ.sigma (receipts rows)

def counter (flag : Nat → Bool) : List Row → Nat
  | [] => 0
  | r :: rs => (lossVisits r.tree flag r.source).card + counter (r.update flag) rs

private theorem flags_tail {n : Nat} (r : Row) (rs : Fin n → Row) (initial : Nat → Bool)
    (s : Fin (n + 1)) :
    flags (Fin.cons r rs) initial s.succ = flags rs (r.update initial) s := by
  induction s using Fin.induction with
  | zero =>
    change flags (Fin.cons r rs) initial (0 : Fin (n + 1)).succ = flags rs (r.update initial) 0
    simp only [flags_succ, Fin.castSucc_zero, flags_zero, Fin.cons_zero]
  | succ i ih =>
    rw [flags_succ, flags_succ]
    simpa only [←Fin.castSucc_succ, Fin.cons_succ] using congrArg (fun flag => (rs i).update flag) ih

theorem counter_sum (rs : List Row) (initial : Nat → Bool) :
    counter initial rs = ∑ i : Fin rs.length,
      (lossVisits (rs.get i).tree (flags rs.get initial i.castSucc) (rs.get i).source).card := by
  induction rs generalizing initial with
  | nil => simp [counter]
  | cons r rs ih =>
    have input : (r :: rs).get = Fin.cons r rs.get := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [counter]
    simp only [List.length_cons, input]
    rw [Fin.sum_univ_succ, ih]
    apply congrArg₂ Nat.add
    · simp only [Fin.cons_zero, Fin.castSucc_zero, flags_zero]
    · apply sum_congr rfl
      intro i _
      have state := flags_tail r rs.get initial i.castSucc
      simpa only [←Fin.castSucc_succ, Fin.cons_succ] using
        congrArg (fun flag => (lossVisits (rs.get i).tree flag (rs.get i).source).card) state.symm

theorem counter_sites (rs : List Row) : counter (fun _ => false) rs = (sites rs.get).card := by
  rw [counter_sum]
  simp only [sites, card_sigma]
  exact sum_congr rfl (fun i _ => congrArg Finset.card (receipt_eq_flags rs.get i).symm)

end ContactLog
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.ContactLog.receipt_eq_flags
#print axioms SplaySplit.Perturbed.ContactLog.counter_sites
