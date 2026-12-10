import SplayTraversal.DateFour
import SplayTraversal.Lifetime

/-! Physical last-contact clocks on a finite word, in the same indexing as
the original ordinary Splay run. -/
namespace SplayTraversal.Physical.Transfer
open BinaryTree SplayTree SplayOrdinary Date Finset
noncomputable section

def heights {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat) : Fin (n+1)→Height :=
  Fin.induction (Date.initial T) (fun i h=>paint h ((i.val+1:Nat):Int) (splaySeq T w i.castSucc) (w i))

@[simp] theorem heights_zero {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat) :
    heights T w 0=Date.initial T:=by simp [heights]

@[simp] theorem heights_succ {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat) (i:Fin n):
    heights T w i.succ=paint (heights T w i.castSucc) ((i.val+1:Nat):Int) (splaySeq T w i.castSucc) (w i):=by
  simp [heights]

theorem last_stamp {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat) {y:Nat} {b:Fin n}
    (seen:y∈visited (splaySeq T w b.castSucc) (w b)) (s:Fin (n+1)) (bs:b.succ ≤ s)
    (quiet:∀k:Fin n,b<k→k.val<s.val→y∉visited (splaySeq T w k.castSucc) (w k)) :
    heights T w s y=(b.val+1:Nat) := by
  induction s using Fin.induction with
  | zero=>have bad:b.val+1 ≤ 0:=bs;omega
  | succ k ih=>
    rw [heights_succ]
    rcases bs.eq_or_lt with eq|lt
    · have bk:b=k:=Fin.ext (Nat.succ.inj (Fin.ext_iff.1 eq))
      subst k;simp [paint,seen]
    · have bk:b<k:=show b.val<k.val from Nat.lt_of_succ_lt_succ lt
      have missed:=quiet k bk (Nat.lt_succ_self _)
      rw [paint,if_neg missed]
      exact ih (show b.succ ≤ k.castSucc from bk)
        (fun q bq qk=>quiet q bq (qk.trans (Nat.lt_succ_self _)))

theorem strict_visit_budget {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat)
    (bst:T.IsBST) (has:∀i,w i∈T) :
    (∑i:Fin n,(visited (splaySeq T w i.castSucc) (w i)).length) ≤ 
      4*∑i:Fin n,(Date.marks (heights T w i.castSucc) (splaySeq T w i.castSucc) (w i)).card+n := by
  let state:=splaySeq T w
  let h:=heights T w
  have inv (s:Fin (n+1)):Valid (h s) (state s) ∧ Cold (h s) ((s.val+1:Nat):Int) (state s):=by
    induction s using Fin.induction with
    | zero=>exact ⟨initial_valid bst,initial_fresh T⟩
    | succ i ih=>
      change Valid (heights T w i.succ) (splaySeq T w i.succ) ∧ _
      simp only [h,state,heights_succ,splaySeq_succ,Fin.val_succ]
      exact ⟨row_valid (seq_bst bst _ _) (seq_member (has i) _ _) ih.2 ih.1,
        next_fresh _ ih.2⟩
  let stock:=fun s=>2*(Date.firmKeys (h s) (state s)).card
  let M:=fun i:Fin n=>(Date.marks (h i.castSucc) (state i.castSucc) (w i)).card
  let A:=fun i:Fin n=>(visited (state i.castSucc) (w i)).length
  have row (i:Fin n): A i+stock i.castSucc ≤ 4*M i+1+stock i.succ:=by
    have step:=Date.rotation_four_row (seq_bst bst w i.castSucc) (seq_member (has i) w i.castSucc)
      (inv i.castSucc).2 (inv i.castSucc).1
    have actual:=visited_native (seq_bst bst w i.castSucc) (seq_member (has i) w i.castSucc)
    have count:=congrArg List.length actual
    simp only [List.length_append,List.length_reverse,List.length_map,List.length_singleton] at count
    dsimp [A,M,stock,h,state] at *
    simp only [heights_succ,splaySeq_succ,Nat.cast_add,Nat.cast_one]
    omega
  have sum:=Finset.sum_le_sum (s:=univ) (fun i _=>row i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at sum
  have tel:=(Fin.sum_univ_castSucc stock).symm.trans (Fin.sum_univ_succ stock)
  have end_:=Date.firms_le_size (h (Fin.last n)) (state (Fin.last n))
  rw [show (state (Fin.last n)).toKeyList=T.toKeyList from seq_keys ..] at end_
  have start:=Date.firms_initial_size T (Date.initial_firm bst)
  have room:stock (Fin.last n) ≤ stock 0:=by
    change 2*(firmKeys _ _).card ≤ 2*(firmKeys _ _).card
    rw [show h 0=Date.initial T from heights_zero ..]
    change _ ≤ 2*(firmKeys (initial T) T).card
    omega
  change (∑i,A i) ≤ 4*∑i,M i+n
  omega

end
end SplayTraversal.Physical.Transfer
#print axioms SplayTraversal.Physical.Transfer.strict_visit_budget
#print axioms SplayTraversal.Physical.Transfer.last_stamp
