module
public import SplayTraversal.HistoricalRows

/-! Uniform actual prior-frame bound for ordinary Splay: for an
injective 231-avoiding sequence of m successfully queried keys in an
independent n-key BST, the aggregate is at most 3n+4m. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {m : Nat}

theorem bill_equation (t : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) :
    (billAt t w i).length=(lowRetired (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+
      (if @decide (Closed w i) (Classical.propDecidable _) then
        (spineWinners (splaySeq t w i.castSucc) (w i) (floorKey w i)).length else 0) := by
  simp only [billAt,billed_length,lowRetired,spineWinners,List.length_reverse]

theorem aggregate_invoice {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) (cost : Fin m→Nat)
    (row : ∀i,cost i ≤ (spineWinners (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+
      (lowRetired (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+2) :
    (∑i,cost i) ≤ 3*(∑i : Fin m,(billAt t w i).length)+4*m := by
  classical
  let state (i : Fin m):=splaySeq t w i.castSucc
  let bill (i : Fin m):=(billAt t w i).length
  let lost (i : Fin m):=(lowRetired (state i) (w i) (floorKey w i)).length
  let wins (i : Fin m):=(spineWinners (state i) (w i) (floorKey w i)).length
  have amounts (i) : bill i=lost i+if Closed w i then wins i else 0 := by
    simpa [state,bill,lost,wins] using bill_equation t w i
  have pays (i) : lost i≤bill i := by rw [amounts]; omega
  have one (i : Fin m) : cost i ≤ bill i+2*nextPrice bill i+4 := by
    have bound:=row i
    change _≤wins i+lost i+2 at bound
    by_cases sealed : Closed w i
    · have both:=amounts i
      simp [sealed] at both
      omega
    · obtain ⟨j,eq,down⟩:=next_of_not_closed av distinct sealed
      have ij : i < j := by change i.val<j.val; omega
      have adjacent : j.castSucc=i.succ := Fin.ext eq
      have nextState : state j=splay (state i) (w i) := by
        unfold state
        rw [adjacent,splaySeq_succ]
      have mem:=seq_member (has j) w j.castSucc
      change w j∈state j at mem
      rw [nextState] at mem
      have arrived := charges_next_left (seq_bst bst _ i.castSucc) (seq_member (has i) _ _) mem
        down (floor_mono w ij.le) (floor_le w (le_refl j))
      change wins i ≤ 2*(lowRetired (splay (state i) (w i)) (w j) (floorKey w j)).length+2 at arrived
      rw [←nextState] at arrived
      change wins i ≤ 2*lost j+2 at arrived
      have same: nextPrice bill i=bill j := by
        have inWord : i.val+1 < m := eq ▸ j.isLt
        have key : (⟨i.val+1,inWord⟩ : Fin m)=j := Fin.ext eq.symm
        simp [nextPrice,inWord,key]
      rw [same]
      have pi:=pays i
      have pj:=pays j
      omega
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at all
  change (∑i : Fin m,cost i) ≤ (∑i,bill i)+2*(∑i,nextPrice bill i)+m*4 at all
  have shifted:=shift_sum bill
  change (∑i : Fin m,cost i) ≤ 3*(∑i,bill i)+4*m
  omega

theorem aggregate_rows {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) (cost : Fin m→Nat)
    (row : ∀i,cost i ≤ (spineWinners (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+
      (lowRetired (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+2) :
    (∑i,cost i) ≤ 3*t.num_nodes+4*m := by
  have raw:=aggregate_invoice w bst has av distinct cost row
  have bound:=inventory w bst has
  omega

theorem historical_linear {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) :
    (∑i : Fin m,(historyKeys t w i).length) ≤ 3*t.num_nodes+4*m := by
  exact aggregate_rows w bst has av distinct _ (history_row w bst has av distinct)

theorem historical_seven {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) (size : t.num_nodes=m) :
    (∑i : Fin m,(historyKeys t w i).length) ≤ 7*m := by
  have budget:=historical_linear w bst has av distinct
  omega

#print axioms historical_linear
#print axioms historical_seven
end SplayTraversal.Physical
