import Mathlib
import Splay.ReceiptCuts
import Splay.AllAgeCases
import Splay.NeighborMatrix

/-! Finite sets of genuine occupied donor/slab positions, including sparse
row names. These are the two rectangle interfaces used by the all-age bills. -/
namespace DequeSplay
open DequeMatrix DequeHorizontal

namespace ReceiptGrid

def support (m : Matrix) (r c : Nat) : Finset (Nat × Nat) :=
  ((Finset.range r) ×ˢ (Finset.range c)).filter (fun p => m p.1 p.2)

theorem nat_sum (f : Nat → Nat) (n : Nat) : (∑ i ∈ Finset.range n, f i) = DequeMatrix.sum n f := by
  induction n with
  | zero => simp [DequeMatrix.sum]
  | succ n ih => rw [Finset.sum_range_succ, ih]; rfl

theorem support_size (m : Matrix) (r c : Nat) : (support m r c).card = mass m r c := by
  rw [support, Finset.card_filter, Finset.sum_product, nat_sum]
  apply sum_eq_on
  intro i _
  exact nat_sum (fun j => if m i j then 1 else 0) c

/-- Map actual coordinates into a bounded Boolean matrix without charging
unused rows or duplicating an occupied position. -/
theorem encode (sites : Finset (Nat × Nat)) (rank : Nat → Nat) (m : Matrix) (r c : Nat)
    (allowed : ∀ p ∈ sites, rank p.1 < r ∧ p.2 < c ∧ m (rank p.1) p.2 = true)
    (inj : ∀ p ∈ sites, ∀ q ∈ sites, rank p.1 = rank q.1 → p.1 = q.1) :
    sites.card ≤ mass m r c := by
  rw [←support_size]
  apply Finset.card_le_card_of_injOn (fun (p : Nat×Nat) => (rank p.1, p.2))
  · intro p mem
    obtain ⟨row,col,hit⟩ := allowed p mem
    simpa [support,row,col] using hit
  · intro p mp q mq eq
    have h₁ : rank p.1 = rank q.1 := congrArg (fun v : Nat × Nat => v.1) eq
    have h₂ := congrArg (Prod.snd (β := Nat) (α := Nat)) eq
    exact Prod.ext (inj p mp q mq h₁) h₂

end ReceiptGrid
namespace Trace
namespace Receipt

variable {H : Trace}

theorem equal_of_acquire (a b : H.Receipt) (donor : a.donor = b.donor)
    (eq : a.acquire = b.acquire) : a=b := by
  apply a.same_pair b donor
  rcases Nat.lt_trichotomy a.target b.target with lt|same|gt
  · have := a.capture_order_same_donor b donor lt
    omega
  · exact same
  · have := b.capture_order_same_donor a donor.symm gt
    omega

end Receipt
namespace ReceiptSites
variable {H : Trace}

noncomputable def sortedRow (E : Finset H.Receipt) (s : Nat) : List H.Receipt :=
  ((E.filter (fun e => e.donor = s)).toList).mergeSort (fun a b => decide (a.acquire ≤ b.acquire))

theorem sorted_mem {E : Finset H.Receipt} {s : Nat} {e : H.Receipt} :
    e ∈ sortedRow E s ↔ e ∈ E ∧ e.donor=s := by
  simp [sortedRow]

theorem sorted_unique (E : Finset H.Receipt) (s : Nat) : (sortedRow E s).Nodup := by
  unfold sortedRow
  exact (List.mergeSort_perm ..).nodup_iff.mpr (Finset.nodup_toList _)

theorem sorted_order (E : Finset H.Receipt) (s : Nat) :
    (sortedRow E s).Pairwise (fun a b => a.acquire < b.acquire) := by
  have ascending := List.pairwise_mergeSort
    (le := fun a b : H.Receipt => decide (a.acquire ≤ b.acquire))
    (by simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega)
    ((E.filter (fun e => e.donor=s)).toList)
  change (sortedRow E s).Pairwise _ at ascending
  apply (ascending.and (sorted_unique E s)).imp_of_mem
  intro a b ma mb cond
  have le : a.acquire ≤ b.acquire := of_decide_eq_true cond.1
  have neq := cond.2
  have da := (sorted_mem.mp ma).2
  have db := (sorted_mem.mp mb).2
  exact Nat.lt_of_le_of_ne le (fun eq => neq (a.equal_of_acquire b (da.trans db.symm) eq))

def lag (E : Finset H.Receipt) (J : TimeSlabs) (e : H.Receipt) : Nat :=
  (E.filter (fun a => a.donor=e.donor ∧ J.upper (J.index e.date)<a.acquire ∧ a.acquire<e.acquire)).card

noncomputable def rows (E : Finset H.Receipt) (J : TimeSlabs) (k K : Nat)
    (short : ∀ e ∈ E, lag E J e < k)
    (cap : ∀ e ∈ E, (H.farTimes e.target).length ≤ K) : H.SlabReceipts J k K where
  entries := sortedRow E
  owner := fun _ _ m => (sorted_mem.mp m).2
  order := sorted_order E
  lag s e mem := by
    classical
    obtain ⟨inE,donor⟩ := sorted_mem.mp mem
    let test := fun a : H.Receipt => decide
      (J.upper (J.index e.date)<a.acquire ∧ a.acquire<e.acquire)
    let xs := (sortedRow E s).filter test
    have nd : xs.Nodup := (sorted_unique E s).filter _
    have whole : xs.toFinset =
        E.filter (fun a => a.donor=e.donor ∧ J.upper (J.index e.date)<a.acquire ∧ a.acquire<e.acquire) := by
      ext a
      simp [xs,test,sorted_mem,donor,and_assoc]
    change xs.length < k
    rw [← List.toFinset_card_of_nodup nd, whole]
    exact short e inE
  activity := fun _ e m => cap e (sorted_mem.mp m).1

noncomputable def sites (E : Finset H.Receipt) (J : TimeSlabs) :=
  E.image (fun e => (e.donor,J.index e.date))

theorem budget (E : Finset H.Receipt) (J : TimeSlabs) (A : Finset Nat) (c k K : Nat)
    (short : ∀ e ∈ E, lag E J e < k)
    (cap : ∀ e ∈ E, (H.farTimes e.target).length ≤ K)
    (donors : ∀ e ∈ E, e.donor ∈ A) (columns : ∀ e ∈ E, J.index e.date < c) :
    (sites E J).card ≤ (k+1)*((5*chunkCoefficient)*((K+2)*max A.card c)+A.card) := by
  classical
  let L := rows E J k K short cap
  let ds := A.sort (·≤·)
  let rank := ds.idxOf
  let R := fun (i : Nat) => ds[i]?.getD 0
  have len : ds.length = A.card := by simp [ds]
  have rd (i j : Nat) (lt : i<j) (hj : j<A.card) : R i < R j := by
    have hi : i<ds.length := by omega
    have endj : j<ds.length := by omega
    have inc := (Finset.sortedLT_sort A) (a := ⟨i,hi⟩) (b := ⟨j,endj⟩) lt
    change ds[i] < ds[j] at inc
    simpa only [R,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem endj,Option.getD_some] using inc
  have rankFacts (s : Nat) (inside : s∈A) : rank s < A.card ∧ R (rank s)=s := by
    have m : s∈ds := by simpa [ds] using inside
    have lt := List.idxOf_lt_length_iff.mpr m
    exact ⟨by dsimp [rank]; omega, by simp [R,rank,List.getElem?_idxOf m]⟩
  have money := L.rectangle A.card c R rd
  apply Nat.le_trans _ money
  apply ReceiptGrid.encode (sites E J) rank (L.matrix R) A.card c
  · intro p m
    obtain ⟨e,me,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨early,same⟩ := rankFacts _ (donors e me)
    refine ⟨early,columns _ me,List.any_eq_true.mpr ⟨e,?_,by simp⟩⟩
    change e ∈ sortedRow E (R (rank e.donor))
    exact sorted_mem.mpr ⟨me,same.symm⟩
  · intro p mp q mq eq
    obtain ⟨e,me,rfl⟩ := Finset.mem_image.mp mp
    obtain ⟨f,mf,rfl⟩ := Finset.mem_image.mp mq
    have a := (rankFacts _ (donors e me)).2
    have b := (rankFacts _ (donors f mf)).2
    exact a.symm.trans ((congrArg R eq).trans b)

end ReceiptSites
end Trace
end DequeSplay
