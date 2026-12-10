import SplayLaminar.MixedPartialVolume

/-! Quantitative end of the sparse analysis. The number of queries is
bounded by their distinct physical names, including in an empty run. -/
namespace SplayLaminar.Mixed.PartialExecution
open Finset SplayTree SplayTraversal.Physical
noncomputable section

theorem dates_le_footprint (E : PartialExecution) : E.dates ≤ E.footprint.card := by
  have sub : (univ : Finset (Fin E.dates)).image E.word ⊆ E.footprint := by
    intro z zm
    obtain ⟨i,_,rfl⟩ := mem_image.1 zm
    apply E.seen_in_footprint i
    change E.word i ∈ visited (splaySeq E.initial E.word i.castSucc) (E.word i)
    rw [visited_native (seq_bst E.initialBST _ _) (seq_member (E.present i) _ _)]
    exact List.mem_append_right _ List.mem_cons_self
  have bound := card_le_card sub
  rw [card_image_of_injective _ E.skeleton.word_injective] at bound
  simpa using bound

theorem absorb (k m T L K J D : Nat) (domain : m ≤ k)
    (visits : T ≤ 20*k+77*m+4*L)
    (raw : 16*L ≤ 16*k+7*16*K+4*(16*16)*J+T)
    (fine : 112*K ≤ D*(m+k)+T)
    (parents : 2048*J ≤ 2*2048*(1+2048)*m+2*T) :
    T ≤ (404+2048*2049+2*D)*k := by
  have cap := Nat.mul_le_mul_left D domain
  rw [Nat.mul_add] at fine
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end
end SplayLaminar.Mixed.PartialExecution
