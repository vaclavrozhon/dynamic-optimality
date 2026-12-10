import Splay.AllAgeIncidences
import Splay.CohortBudgetLinear

/-! Explicit link of the signed geometric height/slack packing to the
original occurrence ledger, with one separately paid omission per round. -/
namespace SplayAllAge
open DequeSplay.CohortBudget

abbrev AdjRecord := ℕ × ℕ × ℕ

def adjRecords (rs : List Release) : List AdjRecord :=
  rs.flatMap (fun r => r.rounds.flatMap
    (fun a => (adj a.members).map (fun x => (r.donor,x))))

def upperAt (h : ℕ → ℕ) (e : AdjRecord) := min (h e.1) (h e.2.1)
def lowerAt (h : ℕ → ℕ) (e : AdjRecord) := min (h e.1) (h e.2.2)

theorem release_cost (h : ℕ → ℕ) (rs : List Release) :
    bill rs (Release.descents h) =
      bill (adjRecords rs) (fun e=>upperAt h e - lowerAt h e) := by
  simp only [adjRecords,bill_flatMap,bill_map,upperAt,lowerAt]
  rfl

theorem actual_levels (q : Account) (t : ℕ)
    (high : ∀ i : Fin (adjRecords q.releases).length,
      upperAt q.height (adjRecords q.releases)[i] ≤ t) :
    q.activeDescents = ∑ j ∈ Finset.range (t+1), ∑g ∈ Finset.range (t+1),
      (sitesAt (Finset.univ : Finset (Fin (adjRecords q.releases).length))
        (fun i => upperAt q.height (adjRecords q.releases)[i])
        (fun i => lowerAt q.height (adjRecords q.releases)[i]) j g).card := by
  unfold Account.activeDescents
  rw [release_cost]
  unfold bill
  rw [indexed_cost]
  exact level_sum _ _ _ t (fun i _ => high i)

/-- The endpoint term covers the possible final ephemeral falling pair on
each actual active row, in exactly the form accounted for by the ledger. -/
theorem active_small {I : Type} (A : I → Account) (counted : I → ℕ) (C D B : ℕ)
    (excluded : ∀ i, (A i).activeDescents ≤ counted i+B*(A i).endpoints)
    (physical : ∀ b, 1≤b → ∀ i,
      b*counted i ≤ b*C*(b^2+1)^3*(A i).input + D*((A i).work+(A i).input)) :
    Small (fun i=>(A i).activeDescents) (fun i=>(A i).work) (fun i=>(A i).input) := by
  intro k
  let b := (2*k+1)*(D+1)
  let fee := b*C*(b^2+1)^3+D
  let eFee := (2*k*B)*(128*(2*k*B)+256)+1
  refine ⟨fee+eFee,?_⟩
  intro i
  have bp : 1≤b := Nat.mul_pos (by omega) (by omega)
  have ordinary := physical b bp i
  have short : (2*k)*counted i ≤ (A i).work + fee*(A i).input := by
    have large : (D+1)*(2*k) ≤ b := by dsimp [b]; nlinarith
    have ffull : b*C*(b^2+1)^3*(A i).input+D*(A i).input ≤ (D+1)*(fee*(A i).input) := by
      have pos := Nat.le_mul_of_pos_left (fee*(A i).input) (show 0<D+1 by omega)
      dsimp [fee] at pos ⊢
      nlinarith only [pos]
    have wfull : D*(A i).work ≤ (D+1)*(A i).work := Nat.mul_le_mul_right _ (by omega)
    have prepaid := Nat.mul_le_mul_right (counted i) large
    have paid : (D+1)*((2*k)*counted i) ≤ (D+1)*((A i).work+fee*(A i).input) := by
      nlinarith only [ordinary,ffull,wfull,prepaid]
    exact Nat.le_of_mul_le_mul_left paid (by omega)
  have endpoint := (A i).endpoint_bound (2*k*B)
  have all := Nat.mul_le_mul_left (2*k) (excluded i)
  change 2*k*B*(A i).endpoints ≤ (A i).work+eFee*(A i).input at endpoint
  have doubled : 2*(k*(A i).activeDescents) ≤ 2*(A i).work+(fee+eFee)*(A i).input := by
    nlinarith only [short,endpoint,all]
  nlinarith only [doubled,Nat.zero_le ((fee+eFee)*(A i).input)]

end SplayAllAge
