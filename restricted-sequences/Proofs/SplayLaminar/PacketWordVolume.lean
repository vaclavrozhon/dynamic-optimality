import SplayLaminar.PacketFarVolume

/-! Contacts and positive dates in a clipped sweep are paid by the original
physical names at those same dates, also when a row retires a passive prefix. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical (visited visited_native seq_bst seq_member)
noncomputable section
attribute [local instance] Classical.propDecidable

theorem frame_names (lo hi : Nat) (fs : List (Frame Nat)) :
    (frameTape lo hi fs).map Prod.fst=(rayKeys fs).filter (inRange lo hi) := by
  induction fs using List.twoStepInduction with
  | nil=>rfl
  | singleton f=>
    by_cases hf:lo≤f.key ∧ f.key≤hi <;> simp [frameTape,taggedPair,select,inRange,rayKeys,hf]
  | cons_cons f g fs ih=>
    have eq : rayKeys (f::g::fs)=rayKeys fs++[g.key,f.key] := by simp [rayKeys,List.append_assoc]
    rw [frameTape,List.map_append,ih,eq,List.filter_append]
    by_cases hf:lo≤f.key ∧ f.key≤hi <;> by_cases hg:lo≤g.key ∧ g.key≤hi <;>
      simp [taggedPair,select,inRange,hf,hg]

private theorem unzip_left {xs : List (Nat×Role)} : xs.unzip.1=xs.map Prod.fst := by
  induction xs with
  | nil=>rfl
  | cons p xs ih=>simp [List.unzip]

namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}

theorem original_contacts {r:SweepRow hi l l' t u} {T : BinaryTree Nat} {x : Nat} {active : Prop}
    (h : r.Original T x active) {m : NearMatch} (matchEq : r.ownMatch=some m) (bst:T.IsBST) (has:x∈T) :
    r.contactsAt=(hitsIn (x+1) hi T x).toFinset := by
  have tape := (h.data m matchEq).2
  have names:r.contactsAt=(ownTape m).unzip.1.toFinset := by
    cases r <;> simp_all [ownMatch,contactsAt]
  rw [names,unzip_left,tape,frame_names,hitsIn,visited_native bst has,List.filter_append]
  simp [rayKeys,inRange]

theorem cash_row {r:SweepRow hi l l' t u} {T : BinaryTree Nat} {x : Nat} {active : Prop}
    (h : r.Original T x active) (bst:T.IsBST) (has:x∈T) :
    r.paidOwn+r.contactsAt.card+r.farVisits.length≤
      if active then (hitsIn l hi T x).length else 0 := by
  have source:=h.source
  have visits:=h.farVisits
  cases matchEq:r.ownMatch with
  | none =>
    have zero:r.contactsAt=∅:=by cases r <;> simp_all [ownMatch,contactsAt]
    have no:r.source=none:=by simp [SweepRow.source,matchEq]
    rw [own_eq,no,zero]
    by_cases present : active <;> by_cases right : hi<x <;> simp [visits,present,right]
  | some m =>
    have data:=h.data m matchEq
    have yes:r.source=some x:=by simp [SweepRow.source,matchEq,data.1]
    have p:active ∧ l≤x ∧ x≤hi:=by
      by_contra np
      simp [np,yes] at source
    rw [own_eq,yes,original_contacts h matchEq bst has]
    simp only [reduceCtorEq,ite_false,visits,p.1,not_lt_of_ge p.2.2,and_false,
      ite_true,List.length_nil,Nat.add_zero]
    let V:=(hitsIn (x+1) hi T x).toFinset
    have nx:x∉V:=by simp [V,hitsIn,inRange]
    have subset: insert x V⊆(hitsIn l hi T x).toFinset:=by
      intro y ym
      rcases Finset.mem_insert.1 ym with rfl|ym
      · apply List.mem_toFinset.2
        apply List.mem_filter.2
        exact ⟨by simp [visited_native bst has],by simp [inRange,p.2]⟩
      · obtain ⟨on,interval⟩:=List.mem_filter.1 (List.mem_toFinset.1 ym)
        simp [inRange] at interval
        exact List.mem_toFinset.2 (List.mem_filter.2 ⟨on,by simp [inRange];omega⟩)
    have count:=(Finset.card_le_card subset).trans (List.toFinset_card_le (hitsIn l hi T x))
    rw [Finset.card_insert_of_notMem nx] at count
    dsimp only [V] at count
    omega
theorem positive_row {r:SweepRow hi l l' t u} {T : BinaryTree Nat} {x : Nat} {active : Prop}
    (h : r.Original T x active) (bst:T.IsBST) (has:x∈T) :
    r.positiveRows ≤ if active ∧ hitsIn l hi T x≠[] then 1 else 0 := by
  have used:=cash_row h bst has
  have single:r.positiveRows≤1:=by
    cases r with
    | idle => simp [positiveRows,paidOwn,farVisits]
    | own => simp [positiveRows,paidOwn,farVisits]
    | far m => simp [positiveRows,paidOwn];split <;> omega
  split
  next => exact single
  next no =>
    have z:r.paidOwn+r.contactsAt.card+r.farVisits.length=0:=by
      by_cases ac:active
      · have nil:hitsIn l hi T x=[]:=by by_contra nn;exact no ⟨ac,nn⟩
        simpa [ac,nil] using used
      · simpa [ac] using used
    have e:r.farVisits=[]:=List.length_eq_zero_iff.1 (by omega)
    simp [positiveRows,e,show r.paidOwn=0 by omega]
end SweepRow

namespace Sweep
variable {n hi : Nat}
private theorem sum_during_eq {a b : Fin (n+1)} (F:Fin n→Nat) :
    (∑i∈during a b,F i)=∑i,if i∈during a b then F i else 0 := by
  rw [←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem word_volume {lo : Fin (n+1)→Nat} {a b : Fin (n+1)} {T : BinaryTree Nat} {w : Fin n→Nat}
    (P : Proper T w lo hi a b) (H : Sweep n hi) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b)) :
    (∑i,((H.step i).paidOwn+(H.step i).contactsAt.card))+H.farVolume ≤
      ∑i∈during a b,(rowHits T w i (lo i.castSucc) hi).length := by
  rw [farVolume,←Finset.sum_add_distrib,sum_during_eq]
  apply Finset.sum_le_sum
  intro i _
  have used:=SweepRow.cash_row (real i) (seq_bst P.bst w _) (seq_member (P.has i) w _)
  by_cases im:i∈during a b
  · have eq: H.cut i.castSucc=lo i.castSucc := (cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
    simpa [im,eq,rowHits] using used
  · simpa [im] using used

theorem word_positives {lo : Fin (n+1)→Nat} {a b : Fin (n+1)} {T : BinaryTree Nat} {w : Fin n→Nat}
    (P : Proper T w lo hi a b) (H : Sweep n hi) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b)) :
    H.positives ≤ ∑i∈during a b,positive T w i (lo i.castSucc) hi := by
  rw [positives,sum_during_eq]
  apply Finset.sum_le_sum
  intro i _
  have used:=SweepRow.positive_row (real i) (seq_bst P.bst w _) (seq_member (P.has i) w _)
  by_cases im:i∈during a b
  · have eq: H.cut i.castSucc=lo i.castSucc := (cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
    by_cases zero:rowHits T w i (lo i.castSucc) hi=[]
    · have zz:hitsIn (lo i.castSucc) hi (splaySeq T w i.castSucc) (w i)=[]:=zero
      simpa [im,eq,positive,zero,zz] using used
    · have nz:hitsIn (lo i.castSucc) hi (splaySeq T w i.castSucc) (w i)≠[]:=zero
      simpa [im,eq,positive,zero,nz] using used
  · simpa [im] using used
end Sweep

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.word_volume
#print axioms SplayLaminar.Packet.Sweep.word_positives
