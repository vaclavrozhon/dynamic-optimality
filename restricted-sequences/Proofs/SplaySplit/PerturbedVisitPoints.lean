import SplaySplit.PerturbedContactLog

/-! The finite actual physical visit set. Every dated key is counted
once on its row, exactly as in the native volume endpoint. -/
namespace SplaySplit.Perturbed
open Finset
noncomputable section

def visitPoints {n : Nat} (rows : Fin n → Row) : Finset (Sigma (fun _ : Fin n => Nat)) :=
  univ.sigma (fun i => (rows i).hits)

theorem visitPoints_card {n : Nat} (rows : Fin n → Row) :
    (visitPoints rows).card = ∑ i : Fin n, (rows i).hits.card := by
  simp only [visitPoints, card_sigma]

theorem visitPoints_mem {n : Nat} {rows : Fin n → Row} {i : Fin n} {y : Nat} :
    (⟨i, y⟩ : Sigma (fun _ : Fin n => Nat)) ∈ visitPoints rows ↔ y ∈ (rows i).hits := by
  simp only [visitPoints, mem_sigma, mem_univ, true_and]

end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.visitPoints_card
