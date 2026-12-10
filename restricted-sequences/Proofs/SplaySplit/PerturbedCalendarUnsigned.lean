import SplaySplit.PerturbedCalendarBudget

/-! The parent table needs no issuing-side split. The native Bracket
interface is already unsigned, so one matrix replaces both signed
matrices. This sharpens both the per-level and total-volume coefficients.
The frozen v1 split theorem and emailed archive are not modified. -/
namespace SplaySplit.Perturbed.Calendar
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {rows : Fin n → Row} (P : Calendar rows)

def projected (j : Nat) : Finset (Nat × Nat) :=
  (univ : Finset (P.Site j)).image (fun x => (P.encode x.val.1 x.val.2, x.val.2))

theorem projected_card (co : P.Coordinates) (j : Nat) :
    (P.projected j).card = (P.strong j).card := by
  have inject : Function.Injective (fun x : P.Site j => (P.encode x.val.1 x.val.2, x.val.2)) := by
    intro x y same
    change (P.encode x.val.1 x.val.2, x.val.2) = (P.encode y.val.1 y.val.2, y.val.2) at same
    obtain ⟨row, column⟩ := Prod.mk.inj same
    exact Subtype.ext (Prod.ext (encode_fiber co x y row).2 column)
  rw [projected, card_image_of_injective _ inject, card_univ, Fintype.card_coe]

theorem projected_cols (j : Nat) :
    ((P.projected j).image Prod.snd).card ≤ (P.roots.filter (fun u => P.level u = j)).card := by
  apply card_le_card
  intro u member
  obtain ⟨pair, pm, rfl⟩ := mem_image.1 member
  obtain ⟨x, _, rfl⟩ := mem_image.1 pm
  exact mem_filter.2 ⟨x.root_mem.2.1, x.root_mem.2.2⟩

theorem projected_rows (nest : P.Nested) (j : Nat) :
    ((P.projected j).image Prod.fst).card ≤ (P.higher j).card := by
  let src := fun pair : Nat × Nat => pair.2 * (n+1) + P.cut pair.1
  suffices sub : (P.projected j).image Prod.fst ⊆ (P.higher j).image src from
    (card_le_card sub).trans card_image_le
  intro u member
  obtain ⟨pair, pm, rfl⟩ := mem_image.1 member
  obtain ⟨x, _, rfl⟩ := mem_image.1 pm
  have old := mem_filter.1 x.property
  have mark := P.mem_marks.1 old.1
  obtain ⟨lift, strict⟩ := promote nest mark.1 old.2
  apply mem_image.2
  refine ⟨(x.val.1, P.parent x.val.2), ?_, rfl⟩
  apply mem_biUnion.2
  refine ⟨P.level (P.parent x.val.2), mem_filter.2
    ⟨mem_image_of_mem _ lift.2.1, ?_⟩, P.mem_marks.2 ⟨lift, rfl⟩⟩
  exact lt_of_eq_of_lt mark.2.symm strict

private theorem projected_mem {j a u : Nat} (member : (a,u) ∈ P.projected j) :
    ∃ x : P.Site j, P.encode x.val.1 x.val.2 = a ∧ x.val.2 = u := by
  obtain ⟨x, _, same⟩ := mem_image.1 member
  exact ⟨x, congrArg Prod.fst same, congrArg Prod.snd same⟩

theorem unsigned_rectangle (co : P.Coordinates) (nest : P.Nested) (j : Nat)
    (bracket : P.Bracket j) (q : Nat) (positive : 0 < q) :
    q * (P.projected j).card ≤ 2 * q * (P.higher j).card +
      q*q * (P.roots.filter (fun u => P.level u = j)).card + (visitPoints rows).card := by
  let fromRow := fun w : Fin n × P.Site j => P.encode (P.owner w.1) w.2.val.2
  let toRow := fun w : Fin n × P.Site j => P.encode w.2.val.1 w.2.val.2
  let toCol := fun w : Fin n × P.Site j => w.2.val.2
  apply (SplayLossSample.fixed_region_any (P.projected j) (P.billable j)
    fromRow toRow toCol ?_ q positive).trans
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (P.projected_rows nest j))
      (Nat.mul_le_mul_left _ (P.projected_cols j))) (P.billable_card co j)
  · intro a b c l r al ac ar bc ab lc cr
    obtain ⟨xL, Lrow, Lcol⟩ := P.projected_mem al
    obtain ⟨xC, Crow, Ccol⟩ := P.projected_mem ac
    obtain ⟨xR, Rrow, Rcol⟩ := P.projected_mem ar
    obtain ⟨xB, Brow, Bcol⟩ := P.projected_mem bc
    obtain ⟨LD, LA⟩ := encode_fiber co xL xC (Lrow.trans Crow.symm)
    obtain ⟨RD, RA⟩ := encode_fiber co xR xC (Rrow.trans Crow.symm)
    have DB := congrArg P.parent (Ccol.trans Bcol.symm)
    have earlier : P.cut xL.val.1 < P.cut xB.val.1 := by
      have packed : P.encode xL.val.1 xL.val.2 < P.encode xB.val.1 xB.val.2 :=
        Lrow.trans_lt (lt_of_lt_of_eq ab Brow.symm)
      simp only [encode, LD.trans DB, Nat.add_lt_add_iff_left] at packed
      exact packed
    obtain ⟨t, own, hit⟩ := bracket xL xR xB (LA.trans RA.symm) (LD.trans DB) (RD.trans DB)
      earlier (Lcol.trans_lt (lt_of_lt_of_eq lc Bcol.symm))
      (Bcol.trans_lt (lt_of_lt_of_eq cr Rcol.symm))
    refine ⟨(t, xB), mem_filter.2 ⟨mem_univ _, hit⟩, ?_, Brow, Bcol⟩
    change P.parent xB.val.2 * (n+1) + P.cut (P.owner t) = a
    rw [own, ←LD.trans DB]
    exact Lrow

theorem unsigned_level (co : P.Coordinates) (nest : P.Nested) (j : Nat)
    (bracket : P.Bracket j) (q : Nat) (positive : 0 < q) :
    q * (P.marks j).card ≤ 2 * q * (P.higher j).card +
      (q*q+q) * (P.roots.filter (fun u => P.level u = j)).card + (visitPoints rows).card := by
  let small := P.roots.filter (fun u => P.level u = j)
  have rest : (P.marks j).card ≤ (P.strong j).card + small.card := by
    let immediate := small.image (fun u => (P.parent u, u))
    have sub : P.marks j ⊆ P.strong j ∪ immediate := by
      rintro ⟨a,u⟩ member
      by_cases same : a = P.parent u
      · exact mem_union_right _ (mem_image.2 ⟨u, mem_filter.2
          ⟨(P.mem_marks.1 member).1.2.1, (P.mem_marks.1 member).2⟩, Prod.ext same.symm rfl⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨member, same⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have matrix := P.unsigned_rectangle co nest j bracket q positive
  rw [P.projected_card co j] at matrix
  have all := Nat.mul_le_mul_left q rest
  rw [Nat.mul_add] at all
  calc
    _ ≤ _ := all
    _ ≤ _ := Nat.add_le_add_right matrix _
    _ = _ := by dsimp only [small]; ring

theorem unsigned_marks_budget (co : P.Coordinates) (nest : P.Nested)
    (levels population k : Nat) (positive : 0 < k)
    (bound : ∀ u ∈ P.roots, P.level u < levels)
    (density : ∀ j < levels, 1024^j * (P.roots.filter (fun u => P.level u = j)).card ≤ population)
    (bracket : ∀ j < levels, P.Bracket j) :
    k * (∑ j ∈ range levels, (P.marks j).card) ≤
      2 * k * (1+k) * population + 2 * (visitPoints rows).card := by
  suffices result : k * (∑ j ∈ range levels, (P.marks j).card) ≤
      2*k*(1+1*k)*population + 2*(visitPoints rows).card by
    simpa only [Nat.one_mul] using result
  apply SplayLossLift.parent_budget levels population (visitPoints rows).card k 1
    (fun j => (P.marks j).card) (fun j => (P.roots.filter (fun u => P.level u = j)).card) density
  intro j jh
  let q := k * 16^j
  have one := P.unsigned_level co nest j (bracket j jh) q (Nat.mul_pos positive (by positivity))
  have high := Nat.mul_le_mul_left (2*q) (P.higher_sum bound j)
  have enlarge := Nat.mul_le_mul_right (∑ l ∈ Ico (j+1) levels, (P.marks l).card)
    (Nat.mul_le_mul_right q (by decide : 2 ≤ 4))
  calc
    q * (P.marks j).card ≤ 2*q*(P.higher j).card +
        (q*q+q)*(P.roots.filter (fun u => P.level u = j)).card + (visitPoints rows).card := one
    _ ≤ 4*q*(∑ l ∈ Ico (j+1) levels, (P.marks l).card) +
        (q*q+q)*(P.roots.filter (fun u => P.level u = j)).card + (visitPoints rows).card :=
      Nat.add_le_add_right (Nat.add_le_add_right (high.trans enlarge) _) _
    _ = _ := by dsimp only [q]; ring

end
end SplaySplit.Perturbed.Calendar


#print axioms SplaySplit.Perturbed.Calendar.unsigned_marks_budget
