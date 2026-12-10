import SplayLaminar.PartialExecution
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (E : PartialExecution)

theorem fee_at (i : Fin E.dates) (y : Nat) :
    E.fee (i.val,y)=if y∈Gap.receiverSet E.initial E.word i then 1 else 0 := by
  simp [fee,i.isLt]

theorem receipts_le (i : Fin E.dates) (lo hi : Nat) (support : Finset Nat)
    (contains : ∀y∈rowHits E.initial E.word i lo hi,y∈support) :
    (localReceipts E.initial E.word i lo hi).card≤∑y∈support,E.fee (i.val,y) := by
  have sub : localReceipts E.initial E.word i lo hi ⊆ support.filter (·∈Gap.receiverSet E.initial E.word i) := by
    intro y ym
    obtain ⟨hit,charged⟩:=mem_inter.1 ym
    exact mem_filter.2 ⟨contains _ (List.mem_toFinset.1 hit),charged⟩
  exact (card_le_card sub).trans_eq (by simp only [card_filter,E.fee_at])

theorem set_partners (D : Finset Nat) (A : Finset (Nat×Nat)) (subset : A⊆(E.scene D).sites) :
    (∑z∈A,E.fee z) ≤ 12*E.dates := by
  have bound (z : Nat×Nat) (mem : z∈A) : z.1<E.dates :=
    (E.sites_mem.1 (subset mem)).choose
  let all := fun i : Fin E.dates=>Gap.receiverSet E.initial E.word i
  have row (i : Fin E.dates) :
      (∑z∈A.filter (fun z=>z.1=i.val),E.fee z) ≤ (all i).card := by
    let S:=A.filter (fun z=>z.1=i.val)
    have replace : (∑z∈S,E.fee z)=(S.filter (fun z=>z.2∈all i)).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro z zm
      have dt : z.1=i.val:=(mem_filter.1 zm).2
      rw [show z=(i.val,z.2) from Prod.ext dt rfl,E.fee_at]
    rw [replace]
    apply card_le_card_of_injOn Prod.snd
    · exact fun z zm=>(mem_filter.1 zm).2
    · intro x xm y ym eq
      exact Prod.ext (((mem_filter.1 (mem_filter.1 xm).1).2).trans ((mem_filter.1 (mem_filter.1 ym).1).2).symm) eq
  apply le_trans _ (Gap.total_receipts E.word E.initialBST E.present E.skeleton.avoids231 E.skeleton.word_injective)
  calc
    (∑z∈A,E.fee z) = ∑i : Fin E.dates,∑z∈A.filter (fun z=>z.1=i.val),E.fee z := by
      rw [Fin.sum_univ_eq_sum_range (fun k : Nat=>∑z∈A.filter (fun z=>z.1=k),E.fee z) E.dates]
      exact (sum_fiberwise_of_maps_to (s:=A) (g:=Prod.fst) (fun z zm=>mem_range.2 (bound z zm)) E.fee).symm
    _ ≤ _ := sum_le_sum (fun i _=>row i)

theorem scene_partners (D : Finset Nat) : (E.scene D).account.partners ≤ 12*E.dates :=
  E.set_partners D _ (filter_subset _ _)

#print axioms scene_partners
end
end SplayLaminar.Preorder.PartialExecution
