import SplayLaminar.ProperGeometry
import SplayTraversal.FringeSingleSpan
import Mathlib.Tactic

namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section

theorem mates_fee {fs : List (Frame Nat)} {x y : Nat} (pair : Mates fs x y) (old : Nat→Bool) (past : old y=true) :
    1≤pairFee old x (fs.map Frame.key) := by
  induction pair with
  | this f g fs => simp [pairFee,past];omega
  | flip f g fs => simp [pairFee,past];omega
  | later f g h ih =>
    have ih1 := ih past
    simp only [List.map_cons,pairFee];omega

namespace Execution
variable (H : Execution)
theorem raw_receipt (i : Fin H.dates) (y : Nat) (h : HistPartner H.word i (splaySeq H.initial H.word i.castSucc) y) :
    1≤H.physicalFee (i.val,y) := by
  obtain ⟨d,di,_,pair⟩ := h
  have prev : H.old i.val (H.word d) := ⟨d.val,di,rfl⟩
  unfold physicalFee frames
  rw [H.state_agrees i]
  exact mates_fee pair _ (decide_eq_true prev)

theorem row_hits_native (i : Fin H.dates) (lo hi : Nat) :
    rowHits H.initial H.word i lo hi=((H.atDate i.val).hits.filter (inRange lo hi)) := by
  unfold rowHits hitsIn
  rw [←H.state_agrees i]
  rfl

theorem receipts_le (i : Fin H.dates) (lo hi : Nat) (support : Finset Nat)
    (contains : ∀z∈rowHits H.initial H.word i lo hi,z∈support) :
    (receiptKeys H.initial H.word i lo hi).card≤∑z∈support,H.physicalFee (i.val,z) := by
  let A:=receiptKeys H.initial H.word i lo hi
  have sub : A⊆support := by
    intro z zm
    exact contains _ (List.mem_toFinset.1 (mem_filter.1 zm).1)
  calc
    A.card = ∑_∈A,1 := by simp
    _ ≤ ∑z∈A,H.physicalFee (i.val,z) := sum_le_sum (fun z zm=>H.raw_receipt i z (mem_filter.1 zm).2)
    _ ≤ _ := sum_le_sum_of_subset sub

theorem visit_futures {R : Finset Nat} {c : Nat} (i : Fin H.dates) {x : Nat}
    (live : H.Alive R c i.val x) (exterior : H.word i≠x) : ∃d : Fin H.dates,i<d ∧ H.word d=x := by
  have fresh := H.live_fresh live
  obtain ⟨_,v,vm,_,owns⟩ := live
  have inside := (request_branch (H.row_mem (mem_range.1 (mem_filter.1 vm).1))).key_mem (owned_inside owns)
  obtain ⟨s,sm,eq⟩ := H.query_date inside
  refine ⟨⟨s,sm⟩,?_,eq⟩
  apply lt_of_not_ge
  intro rev
  change s ≤ i.val at rev
  rcases rev.eq_or_lt with same|early
  · apply exterior; change (H.row i.val).key=x; rwa [←same]
  · exact fresh ⟨s,early,eq⟩

#print axioms raw_receipt
#print axioms receipts_le
#print axioms visit_futures
end Execution
end
end SplayLaminar.Preorder
