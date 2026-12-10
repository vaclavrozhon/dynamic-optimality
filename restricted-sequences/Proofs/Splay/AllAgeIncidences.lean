module
public import Splay.AllAgeBills

/-! Canonical level and slack coordinates for each physical drop occurrence.
Indexing by positions permits equal spatial triples to repeat in the input
list without merging their charges. -/
@[expose] public section
namespace SplayAllAge

def sitesAt {X : Type*} (E : Finset X) (upper lower : X → ℕ) (j g : ℕ) :=
  E.filter (fun e => lower e<j ∧ j≤upper e ∧ upper e-j=g)

theorem gap_injective (J : Finset ℕ) (upper : ℕ) (eligible : ∀ j∈J,j≤upper) :
    Set.InjOn (fun j=>upper-j) (↑J : Set ℕ) := by
  intro j hj k hk eq
  change upper-j=upper-k at eq
  have a := eligible j hj
  have b := eligible k hk
  omega

theorem level_sum {X : Type*} (E : Finset X) (upper lower : X → ℕ) (t : ℕ)
    (high : ∀e∈E, upper e ≤ t) :
    (∑ e∈E,(upper e - lower e)) =
      ∑ j∈Finset.range (t+1),∑ g∈Finset.range (t+1),(sitesAt E upper lower j g).card := by
  classical
  let R := Finset.range (t+1)
  let mask (e : X) (j g : ℕ) : ℕ := if lower e<j ∧ j≤upper e ∧ upper e-j=g then 1 else 0
  have perKey (e : X) (he : e∈E) : upper e - lower e = ∑ j∈R, ∑g∈R,mask e j g := by
    have count (j : ℕ) : (∑ g∈R, mask e j g) = if lower e<j ∧ j≤upper e then 1 else 0 := by
      by_cases hit : lower e<j ∧ j≤upper e
      · have gap : upper e-j ∈ R := Finset.mem_range.mpr (by have := high e he; omega)
        simp only [hit,↓reduceIte]
        have eq (g : ℕ) : mask e j g = if upper e-j=g then 1 else 0 := by simp [mask,hit.1,hit.2]
        simp only [eq]
        simp [Finset.sum_ite_eq,gap]
      · have none (g : ℕ) : mask e j g=0 := by
          simp only [mask]
          rw [if_neg (fun h => hit ⟨h.1,h.2.1⟩)]
        simp [hit,none]
    simp_rw [count]
    rw [← Finset.sum_filter]
    have eq : R.filter (fun j=>lower e<j ∧ j≤upper e) = Finset.Ioc (lower e) (upper e) := by
      ext j
      simp only [R,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc]
      have := high e he
      omega
    simp [eq]
  have rhs (j g : ℕ) : (sitesAt E upper lower j g).card = ∑ e∈E,mask e j g := by
    simp [mask,← Finset.sum_filter,sitesAt]
  change _ = ∑ j∈R,∑g∈R,(sitesAt E upper lower j g).card
  simp_rw [rhs]
  calc
    _ = ∑ e∈E,∑ j∈R,∑g∈R,mask e j g := Finset.sum_congr rfl perKey
    _ = ∑ j∈R,∑e∈E,∑g∈R,mask e j g := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun j _ => Finset.sum_comm)

theorem coordinate_cover {X : Type*} [DecidableEq X] (E : Finset X)
    (upper lower : X → ℕ) (t : ℕ) (high : ∀ e∈E,upper e≤t)
    (good bad : ℕ → ℕ → Finset X)
    (classify : ∀ j∈Finset.range (t+1), ∀ g∈Finset.range (t+1),
      sitesAt E upper lower j g ⊆ good j g ∪ bad j g) :
    (∑e∈E,(upper e - lower e)) ≤
      (∑j∈Finset.range (t+1), ∑g∈Finset.range (t+1),(good j g).card) +
      (∑j∈Finset.range (t+1), ∑g∈Finset.range (t+1),(bad j g).card) := by
  rw [level_sum E upper lower t high]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j hj=> Finset.sum_le_sum (fun g hg =>
    (Finset.card_le_card (classify j hj g hg)).trans (Finset.card_union_le _ _)))

theorem indexed_cost {V : Type*} (xs : List V) (f : V → ℕ) :
    (xs.map f).sum = ∑ i : Fin xs.length,f xs[i] := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (by
    conv_lhs => rw [← List.ofFn_getElem (xs := xs)]
    simp)

end SplayAllAge
