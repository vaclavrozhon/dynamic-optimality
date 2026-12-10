import SplayLaminar.NativeReceipts
import Mathlib.Tactic

/-! A family of concrete physical virgin or moving interval queries,
on an arbitrary subset of dates, pays at most the original budgets of
its single atom. Numeric gaps and unretained dates contribute nothing. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

theorem interval_receipt_sum (S : Finset (Fin H.dates)) (D K : Finset Nat) (c : Nat)
    (lo hi : Fin H.dates→Nat)
    (nodes : ∀i∈S,∀y∈rowHits H.initial H.word i (lo i) (hi i),i.val∈K ∧ color D y=c) :
    (∑i∈S,(receiptKeys H.initial H.word i (lo i) (hi i)).card)≤H.atomPartners D K c := by
  let A := (H.rawOn K).filter (fun z=>color D z.2=c)
  let F := fun t : Nat=>A.filter (fun z=>z.1=t)
  let amount := fun t=>∑z∈F t,H.physicalFee z
  have atRow (i : Fin H.dates) (im : i∈S) : (receiptKeys H.initial H.word i (lo i) (hi i)).card≤amount i.val := by
    have inside (y : Nat) (hit : y∈rowHits H.initial H.word i (lo i) (hi i)) : y∈(F i.val).image Prod.snd := by
      obtain ⟨kept,col⟩ := nodes i im y hit
      rw [H.row_hits_native] at hit
      exact mem_image.2 ⟨(i.val,y),mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2
        ⟨H.mem_sites.2 ⟨i.isLt,(List.mem_filter.1 hit).1⟩,kept⟩,col⟩,rfl⟩,rfl⟩
    apply (H.receipts_le i (lo i) (hi i) _ inside).trans_eq
    unfold amount
    rw [sum_image]
    · apply sum_congr rfl
      intro z zm
      exact congrArg H.physicalFee (Prod.ext (mem_filter.1 zm).2.symm rfl)
    · intro x xm y ym same
      exact Prod.ext ((mem_filter.1 xm).2.trans (mem_filter.1 ym).2.symm) same
  calc
    _ ≤ ∑i∈S,amount i.val := sum_le_sum atRow
    _ ≤ ∑i : Fin H.dates,amount i.val := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      exact sum_fiberwise_of_maps_to (s:=A) (g:=Prod.fst) (fun z zm=>
        mem_range.2 (H.mem_sites.1 (mem_filter.1 (mem_filter.1 zm).1).1).1) H.physicalFee

theorem interval_positive_sum (S : Finset (Fin H.dates)) (R : Finset Nat) (c : Nat)
    (lo hi : Fin H.dates→Nat)
    (nodes : ∀i∈S,∀y∈rowHits H.initial H.word i (lo i) (hi i),i.val∈H.rowsOf R ∧ H.Alive R c i.val y) :
    (∑i∈S,positive H.initial H.word i (lo i) (hi i))≤H.atomDates (H.forkNames R) (H.rowsOf R) c := by
  let pos := S.filter (fun i=>rowHits H.initial H.word i (lo i) (hi i)≠[])
  have num : (∑i∈S,positive H.initial H.word i (lo i) (hi i))=pos.card := by
    unfold positive pos
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    split <;> simp [*]
  rw [num]
  apply card_le_card_of_injOn Fin.val
  · intro i im
    obtain ⟨keep,nonempty⟩ := mem_filter.1 im
    obtain ⟨y,hit⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨kept,live⟩ := nodes i keep y hit
    rw [H.row_hits_native] at hit
    have raw := (List.mem_filter.1 hit).1
    exact mem_filter.2 ⟨kept,mem_image.2 ⟨y,(H.mem_fresh i.isLt).2
      ⟨raw,(H.fresh_iff i.isLt raw).1 (H.live_fresh live)⟩,live.1⟩⟩
  · intro a _ b _ eq
    exact Fin.ext eq

#print axioms interval_receipt_sum
#print axioms interval_positive_sum
end
end SplayLaminar.Preorder.Execution
