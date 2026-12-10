import Splay.RelaxedEncounter
import Splay.ReceiptSites

/-! Sparse row and date coordinates for the single encounter calendar. -/
namespace DequeSplay.Relaxed.Trace.Encounter
variable {κ : Nat}
open DequeMatrix DequeHorizontal

noncomputable def sites {ι : Type*} {H : Trace κ} (E : Finset ι) (mark : ι→H.Encounter)
    (J : TimeSlabs) : Finset (Nat×Nat) :=
  E.image fun u=>((mark u).donor,J.index (mark u).date)

theorem sites_budget {ι : Type*} {H : Trace κ} (E : Finset ι) (mark : ι→H.Encounter)
    (J : TimeSlabs) (A : Finset Nat) (c k K : Nat)
    (short : ∀u∈E,(mark u).macroLag J<k)
    (cap : ∀u∈E,(H.farTimes (mark u).target).length≤K)
    (donors : ∀u∈E,(mark u).donor∈A)
    (columns : ∀u∈E,J.index (mark u).date<c) :
    (sites E mark J).card≤(k+1)*((5*chunkCoefficient)*((K+2)*max A.card c)+A.card) := by
  classical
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
  apply Nat.le_trans _ (rectangle H J k K A.card c R rd)
  apply ReceiptGrid.encode (sites E mark J) rank (matrix H J k K R) A.card c
  · intro p m
    obtain ⟨u,mem,rfl⟩:=Finset.mem_image.mp m
    obtain ⟨inRow,same⟩:=rankFacts _ (donors u mem)
    exact ⟨inRow,columns u mem,matrix_hit.mpr ⟨mark u,same.symm,rfl,short u mem,cap u mem⟩⟩
  · intro p mp q mq eq
    obtain ⟨u,mu,rfl⟩:=Finset.mem_image.mp mp
    obtain ⟨v,mv,rfl⟩:=Finset.mem_image.mp mq
    have a:= (rankFacts _ (donors u mu)).2
    have b:= (rankFacts _ (donors v mv)).2
    exact a.symm.trans ((congrArg R eq).trans b)

end DequeSplay.Relaxed.Trace.Encounter
