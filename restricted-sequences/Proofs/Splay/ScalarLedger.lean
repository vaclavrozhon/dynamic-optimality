import Splay.ScalarRows

/-! The total number of nonempty batches and that of intrablock pairs.
Empty steps permit arbitrary intervening monotone changes in the field. -/
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section

structure Program (n d : ℕ) where
  field : Field n
  count : ℕ→ℕ
  batch : ∀t, Batch field d t (count t)

namespace Batch
def empty {n} (A : Field n) (d t : ℕ) : Batch A d t 0 where
  u := 0
  p := Fin.elim0
  z := Fin.elim0
  az i := i.elim0
  apart i := i.elim0
  low i := i.elim0
  pSeen i := i.elim0
  zSeen i := i.elim0
  moved i := i.elim0
  clean i := i.elim0
  shallow i := i.elim0
end Batch
namespace Program
variable {n d : ℕ} (P : Program n d)

def cost (m : ℕ) : ℕ := ∑t∈range m, P.count t

def paid (m : ℕ) : Finset ℕ := (range m).filter (fun t=>0<P.count t)

theorem credit_increases (A : Field n) (dp : 0<d) (t : ℕ) :
    totalCredit A d t≤totalCredit A d (t+1) :=
  sum_le_sum (fun j _=>credit_mono dp (A.depth_decreases t j))

theorem paid_bill (dp : 0<d) (m : ℕ) : (P.paid m).card≤16*d*n := by
  classical
  have bound : ∀r, ((P.paid r).card : ℚ)≤totalCredit P.field d r := by
    intro r; induction r with
    | zero => simpa [paid,totalCredit] using (sum_nonneg (s:=Finset.univ) (fun j _=>credit_zero_le d (P.field.depth 0 j)))
    | succ r ih =>
      rw [paid,range_add_one,filter_insert]
      by_cases h : 0<P.count r
      · simp only [h,ite_true]
        rw [card_insert_of_notMem (by simp)]
        have gain := batch_gain (P.batch r) dp h
        change ((_ : ℕ):ℚ)≤_
        push_cast
        change ((P.paid r).card : ℚ)+1≤_
        linarith
      · simp only [h,ite_false]
        exact ih.trans (credit_increases P.field dp r)
  have cap : totalCredit P.field d m≤16*(d:ℚ)*n := by
    calc
      _ ≤ ∑_j : Fin n, 16*(d:ℚ) := sum_le_sum (fun j _=>credit_cap dp _)
      _ = _ := by simp; ring
  exact_mod_cast (bound m).trans cap

theorem time_mono {u v : ℕ} (lt : u≤v) {j a} (h : P.field.seen v j a) : P.field.seen u j a := by
  induction lt with
  | refl => exact h
  | step _ ih => exact ih (P.field.later _ _ _ h)

theorem pair_injective {t u : ℕ} {i : Fin (P.count t)} {j : Fin (P.count u)}
    (p : (P.batch t).p i=(P.batch u).p j) (z : (P.batch t).z i=(P.batch u).z j) :
    t=u := by
  have earlier : ∀{t u : ℕ} {i : Fin (P.count t)} {j : Fin (P.count u)},
      (P.batch t).p i=(P.batch u).p j → (P.batch t).z i=(P.batch u).z j → ¬t<u := by
    intro t u i j pw zw lt
    apply (P.batch t).moved i
    apply P.time_mono (u:=t+1) (v:=u) (by omega)
    rw [pw,zw]
    exact P.field.upper _ _ ((P.batch u).low j) ((P.batch u).zSeen j)
  have := earlier p z; have := earlier p.symm z.symm; omega

/-- All intra-block pairs are distinct over the full history. Encode the
loser by its offset from the left boundary of the common block. -/
def locals (w : ℕ) (t : ℕ) : Finset (Fin (P.count t)) :=
  univ.filter (fun i=>((P.batch t).p i).val/w=((P.batch t).z i).val/w)

theorem local_bill {w : ℕ} (wp : 0<w) (m : ℕ) :
    ∑t∈range m, (P.locals w t).card≤n*w := by
  classical
  let records := (range m).sigma (fun t=>P.locals w t)
  let code := fun z : (Σ t,Fin (P.count t))=>
    ((P.batch z.1).p z.2, (⟨((P.batch z.1).z z.2).val%w,Nat.mod_lt _ wp⟩ : Fin w))
  have inj : Set.InjOn code records := by
    rintro ⟨t,i⟩ mi ⟨u,j⟩ mj eq
    have peq := congrArg Prod.fst eq
    have rem := congrArg (fun a:Fin n×Fin w=>a.2.val) eq
    change (P.batch t).p i=(P.batch u).p j at peq
    change ((P.batch t).z i).val%w=((P.batch u).z j).val%w at rem
    have ti := (Finset.mem_filter.mp (Finset.mem_sigma.mp mi).2).2
    have uj := (Finset.mem_filter.mp (Finset.mem_sigma.mp mj).2).2
    change ((P.batch t).p i).val / w = ((P.batch t).z i).val / w at ti
    change ((P.batch u).p j).val / w = ((P.batch u).z j).val / w at uj
    have block : ((P.batch t).z i).val/w=((P.batch u).z j).val/w := by rw [←ti,←uj,peq]
    have zeq : (P.batch t).z i=(P.batch u).z j := Fin.ext (by
      calc
        _ = ((P.batch t).z i).val%w+w*(((P.batch t).z i).val/w) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [rem,block,Nat.mod_add_div])
    obtain rfl := P.pair_injective peq zeq
    obtain rfl := (P.batch t).pStrict.injective peq
    rfl
  have a := card_le_univ (records.image code)
  rw [Finset.card_image_of_injOn inj] at a
  simpa [records] using a

end Program
end
end DequeSplay.ScalarMatching

