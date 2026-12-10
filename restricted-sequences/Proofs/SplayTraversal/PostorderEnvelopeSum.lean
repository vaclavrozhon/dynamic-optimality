import SplayTraversal.PostorderRecordPrice
import SplayTraversal.PostorderRows

/-! Index the record-only charge on the same native physical rows as the
upper/lower partition. No order restriction is needed on the requests. -/
namespace SplayTraversal.Physical.Postorder
open BinaryTree SplayTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n:Nat}

private theorem tail_state (T:BinaryTree Nat) (w:Fin (n+1)→Nat) (j:Fin (n+1)) :
    splaySeq T w j.succ = splaySeq (splay T (w 0)) (fun i:Fin n=>w i.succ) j := by
  induction j using Fin.induction with
  | zero=>rw [splaySeq_succ];rfl
  | succ j ih=>
    rw [splaySeq_succ,splaySeq_succ]
    exact congrArg (fun t=>splay t (w j.succ)) ih

private theorem tail_path (T:BinaryTree Nat) (w:Fin (n+1)→Nat) (j:Fin n) :
    Mixed.path T w j.succ = Mixed.path (splay T (w 0)) (fun i:Fin n=>w i.succ) j :=
  congrArg (fun t=>visited t (w j.succ)) (tail_state T w j.castSucc)

private theorem covered_succ (w:Fin (n+1)→Nat) (i:Fin n) (y:Nat) :
    Covered w i.succ y ↔ y≤w 0 ∨ Covered (fun j:Fin n=>w j.succ) i y := by
  constructor
  · rintro ⟨k,ki,yw⟩
    cases k using Fin.cases with
    | zero=>exact .inl yw
    | succ j=>exact .inr ⟨j,Fin.succ_lt_succ_iff.mp ki,yw⟩
  · rintro (h|⟨j,ji,h⟩)
    · exact ⟨0,show (0 : Nat) < i.val + 1 by omega,h⟩
    · exact ⟨j.succ,Fin.succ_lt_succ_iff.mpr ji,h⟩

private def guarded (T:BinaryTree Nat) (m:Nat) (w:Fin n→Nat) (i:Fin n) :=
  (Mixed.path T w i).toFinset.filter fun y=>m<y ∧ ¬Covered w i y

private theorem guarded_bill (T:BinaryTree Nat) (m:Nat) (w:Fin n→Nat) :
    (∑i:Fin n,(guarded T m w i).card) ≤ Record.upperBill T m (List.ofFn w) := by
  induction n generalizing T m with
  | zero=>simp [Record.upperBill]
  | succ n ih=>
    rw [Fin.sum_univ_succ,List.ofFn_succ,Record.upperBill]
    apply Nat.add_le_add
    · apply le_trans (b:=((visited T (w 0)).filter (fun y=>decide (m<y))).toFinset.card)
      · apply card_le_card
        intro y ym
        rcases mem_filter.mp ym with ⟨hit,fresh⟩
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hit,decide_eq_true fresh.1⟩)
      · exact List.toFinset_card_le _
    · convert ih (splay T (w 0)) (max m (w 0)) (fun j:Fin n=>w j.succ) using 1
      apply sum_congr rfl
      intro j _
      congr 1
      ext y
      simp [guarded,tail_path,covered_succ,max_lt_iff,and_assoc,and_left_comm]

theorem exposed_envelope (T:BinaryTree Nat) (w:Fin n→Nat) :
    (∑i:Fin n,(exposedUpper T w i).card) ≤ Record.envelopeBill T (List.ofFn w) := by
  cases n with
  | zero=>simp [Record.envelopeBill]
  | succ n=>
    rw [Fin.sum_univ_succ,List.ofFn_succ,Record.envelopeBill]
    apply Nat.add_le_add
    · exact (card_le_card (filter_subset ..)).trans (List.toFinset_card_le _)
    · apply le_trans _ (guarded_bill (splay T (w 0)) (w 0) (fun j:Fin n=>w j.succ))
      apply sum_le_sum
      intro j _
      apply card_le_card
      intro y ym
      obtain ⟨hit,_,new⟩:=mem_filter.mp ym
      have h:¬(y≤w 0 ∨ Covered (fun j:Fin n=>w j.succ) j y):=fun z=>new ((covered_succ ..).mpr z)
      exact mem_filter.mpr ⟨tail_path T w j ▸ hit,lt_of_not_ge (fun z=>h (.inl z)),fun z=>h (.inr z)⟩

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.exposed_envelope
