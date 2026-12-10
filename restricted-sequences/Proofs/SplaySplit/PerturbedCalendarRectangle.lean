import SplaySplit.PerturbedCalendarCells
import SplaySplit.PerturbedVisitPoints
import SplayLaminar.LossSample

/-! Charge every witness of a sampled table to its genuine physical (date,key).
The region identifier on an old row is recovered from the selected target. -/
namespace SplaySplit.Perturbed.Calendar
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {rows : Fin n → Row} (P : Calendar rows)

def billable (j : Nat) : Finset (Fin n × P.Site j) :=
  univ.filter fun x => (P.witness x.2).target ∈ (rows x.1).hits

theorem billable_card (co : P.Coordinates) (j : Nat) :
    (P.billable j).card ≤ (visitPoints rows).card := by
  apply card_le_card_of_injOn (fun w : Fin n × P.Site j =>
    (⟨w.1, (P.witness w.2).target⟩ : Sigma (fun _ : Fin n => Nat)))
  · intro w wm
    exact visitPoints_mem.2 (mem_filter.1 wm).2
  · intro w _ v _ eq
    exact Prod.ext (congrArg Sigma.fst eq)
      (Site.same_name co w.2 v.2 (congrArg (fun point => point.2) eq))

/-- An earlier piece touched a selected target that a later piece will lose.
Only the two outer genuine tips are needed. -/
def Bracket (j : Nat) : Prop :=
  ∀ l r b : P.Site j,
    l.val.1 = r.val.1 →
    P.parent l.val.2 = P.parent b.val.2 → P.parent r.val.2 = P.parent b.val.2 →
    P.cut l.val.1 < P.cut b.val.1 → l.val.2 < b.val.2 → b.val.2 < r.val.2 →
    ∃ t : Fin n, P.owner t = l.val.1 ∧
      (P.witness b).target ∈ (rows t).hits

private theorem signed_mem {j : Nat} {s : Bool} {a u : Nat} (e : (a,u) ∈ P.signed j s) :
    ∃x : P.Site j, P.encode x.val.1 x.val.2 = a ∧ x.val.2 = u := by
  obtain ⟨x,_,exactly⟩ := mem_image.mp e
  exact ⟨x,congrArg Prod.fst exactly,congrArg Prod.snd exactly⟩

theorem signed_rectangle (co : P.Coordinates) (nest : P.Nested) (j : Nat)
    (br : P.Bracket j) (s : Bool) (q : Nat) (hq : 0 < q) :
    q*(P.signed j s).card ≤
      2*q*(P.higher j).card + q*q*(P.roots.filter (fun u=>P.level u=j)).card + (visitPoints rows).card := by
  let frm (w : Fin n × P.Site j) := P.encode (P.owner w.1) w.2.val.2
  let dest (w : Fin n × P.Site j) := P.encode w.2.val.1 w.2.val.2
  let col (w : Fin n × P.Site j) := w.2.val.2
  apply (SplayLossSample.fixed_region_any (P.signed j s) (P.billable j) frm dest col ?_ q hq).trans
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (signed_rows nest j s))
      (Nat.mul_le_mul_left _ (P.signed_cols j s))) (P.billable_card co j)
  · intro a b c l r al ac ar bc ab lc cr
    obtain ⟨xL,Lrow,Lcol⟩ := P.signed_mem al
    obtain ⟨xC,Crow,Ccol⟩ := P.signed_mem ac
    obtain ⟨xR,Rrow,Rcol⟩ := P.signed_mem ar
    obtain ⟨xB,Brow,Bcol⟩ := P.signed_mem bc
    obtain ⟨LD,LA⟩ := encode_fiber co xL xC (Lrow.trans Crow.symm)
    obtain ⟨RD,RA⟩ := encode_fiber co xR xC (Rrow.trans Crow.symm)
    have CB := Ccol.trans Bcol.symm
    have DB := congrArg P.parent CB
    have early : P.cut xL.val.1 < P.cut xB.val.1 := by
      have pair : P.encode xL.val.1 xL.val.2 < P.encode xB.val.1 xB.val.2 :=
        Lrow.trans_lt (lt_of_lt_of_eq ab Brow.symm)
      simp only [encode,LD.trans DB,Nat.add_lt_add_iff_left] at pair
      exact pair
    obtain ⟨t,oa,hit⟩ := br xL xR xB (LA.trans RA.symm) (LD.trans DB) (RD.trans DB)
      early (Lcol.trans_lt (lt_of_lt_of_eq lc Bcol.symm)) (Bcol.trans_lt (lt_of_lt_of_eq cr Rcol.symm))
    refine ⟨(t,xB),mem_filter.mpr ⟨mem_univ _,hit⟩,?_,Brow,Bcol⟩
    change P.parent xB.val.2 * (n+1) + P.cut (P.owner t) = a
    rw [oa,← LD.trans DB]
    exact Lrow

theorem level_recurrence (co : P.Coordinates) (nest : P.Nested) (j : Nat)
    (br : P.Bracket j) (q : Nat) (hq : 0 < q) :
    q*(P.marks j).card ≤ 4*q*(P.higher j).card +
      (2*q*q+q)*(P.roots.filter (fun u=>P.level u=j)).card + 2*(visitPoints rows).card := by
  let small := P.roots.filter (fun u=>P.level u=j)
  have rest : (P.marks j).card ≤ (P.strong j).card + small.card := by
    let trivial := small.image (fun u => (P.parent u,u))
    have sub : P.marks j ⊆ P.strong j ∪ trivial := by
      rintro ⟨a,u⟩ hm
      by_cases eq : a=P.parent u
      · exact mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr
          ⟨(P.mem_marks.mp hm).1.2.1,(P.mem_marks.mp hm).2⟩,Prod.ext eq.symm rfl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,eq⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have a := P.signed_rectangle co nest j br false q hq
  have b := P.signed_rectangle co nest j br true q hq
  have tall := Nat.mul_le_mul_left q (rest.trans (Nat.add_le_add_right (signs_cover co j) _))
  dsimp only [small] at tall
  rw [mul_add,mul_add] at tall
  calc
    _ ≤ _ := tall
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add a b) _
    _ = _ := by ring

end
end SplaySplit.Perturbed.Calendar

#print axioms SplaySplit.Perturbed.Calendar.level_recurrence
