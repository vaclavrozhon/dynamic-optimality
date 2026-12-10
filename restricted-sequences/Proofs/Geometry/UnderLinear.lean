import Audits.RunCalendar
import Geometry.UnderGrid
import Geometry.UnderSealing
import Geometry.UnderFanCost

/-! All contacts of a completed receiving arm with arbitrary external far
cutoffs and near cutoffs at or below the departing source's old height.
All pushes precede the near deletions in this arm model. -/
namespace DequeUnder.Arm
open DequeGrid DequeRuns DequeRunCalendar
variable (A : DequeUnder.Arm)

def slabPrice : Nat := 1+12*DequeRawSlab.Input.squareConstant

def rawCoefficient : Nat := 42+(6*(2+DequeRunCalendar.Trace.price)+6+3*slabPrice)

def scanCoefficient : Nat := rawCoefficient+2

noncomputable def runCalendar (n : Nat) : DequeRunCalendar.Trace (A.runTable n) where
  cal := A.calendar
  sealing := A.sealing
  dates := A.fullFarDates
  parent := A.receiptRow
  farKnown := fun x _ t f => A.fullFarDates_mem.mpr f
  siblings := by
    intro a _ b _ t sameKind rowEq ab ad bb bd
    change A.birth (a/3)<t at ab
    change A.birth (b/3)<t at bb
    change t<a/3 at ad
    change t<b/3 at bd
    by_cases own : a%3=1
    · have same : b%3=1 := sameKind ▸ own
      simpa [receiptRow,own,same] using rowEq
    · have same : ¬b%3=1 := sameKind ▸ own
      have parents : A.stackParent (a/3)=A.stackParent (b/3) := by
        simpa [receiptRow,own,same] using rowEq
      exact A.underSibling ⟨ab,Nat.le_of_lt ad⟩ ⟨bb,Nat.le_of_lt bd⟩ parents
  delivered := fun _ _ _ edge interior => A.one_site_receipt edge interior

theorem full_far_mass (n : Nat) :
    (A.runTable n).heightSum (fun x=>(A.fullFarDates x).length)≤n := by
  have each (x : Nat) (hx : x∈List.range n) :
      (A.fullFarDates x).length≤(A.farDates x n).length := by
    apply (A.far_dates_nodup x (x+1)).length_le_of_subset
    intro t ht
    have f := A.fullFarDates_mem.mp ht
    exact A.farDates_mem.mpr ⟨Nat.lt_trans (A.far_live f).2 (List.mem_range.mp hx),f⟩
  exact Nat.le_trans (DequeGrid.le_sum (List.range n) _ _ each)
    (A.far_lifetime_volume (List.range n) List.nodup_range n)

theorem raw_linear (n : Nat) : (A.runTable n).rawSize ≤ rawCoefficient*n := by
  let G := A.runTable n
  let F := fun x=>(A.fullFarDates x).length
  have nongrow := (A.runCalendar n).nongrowth
  change G.mass (Table.nonGrowth (Grid.logHeight F)) ≤ 18*n+3*((2+DequeRunCalendar.Trace.price)*G.heightSum F) at nongrow
  have sparse := G.linear_from_receipts F slabPrice (by intro t pos; simpa only [slabPrice,Nat.mul_assoc] using A.runSlabTurns n t pos)
  change G.rawSize ≤ 6*n+2*G.mass (Table.nonGrowth (Grid.logHeight F))+(6+3*slabPrice)*G.heightSum F at sparse
  have paid := A.full_far_mass n
  change G.heightSum F≤n at paid
  have cost := Nat.mul_le_mul_left (6*(2+DequeRunCalendar.Trace.price)+6+3*slabPrice) paid
  change G.rawSize≤rawCoefficient*n
  unfold rawCoefficient
  simp only [Nat.add_mul,Nat.mul_assoc] at nongrow sparse cost ⊢
  omega

/-- Every actual raw adjacency on the indicated rows maps to its one
delivery slot. Projecting the two endpoints back to physical names
preserves the length of the finite cover. -/
theorem touches_from_grid (n : Nat) (complete : ∀x,A.birth x<x→x<n) :
    ((List.range n).map (fun t=>(A.hits t).length)).sum≤(A.runTable n).rawSize+2*n := by
  let G := A.runTable n
  let names := fun e : Nat×Nat => (e.1/3,e.2)
  have cover (t : Nat) (_ : t∈List.range n) (p z : Nat) (atRow : A.raw.AdjAt t p z) :
      (p,z)∈G.rawEdges.map names := by
    let i := A.raw.kind p z
    have reg : i<3 := (A.runFan n).small (show A.raw.Adj p z from ⟨t,atRow⟩)
    have hp := (A.raw.live atRow.2.1).1
    have hz := (A.raw.live atRow.2.2.1).1
    change A.birth p<p at hp
    change A.birth z<z at hz
    have pn := complete p hp
    have zn := complete z hz
    have own : (3*p+i)/3=p := by omega
    have md : (3*p+i)%3=i := by omega
    apply List.mem_map.mpr
    refine ⟨(3*p+i,z),Table.raw_mem.mpr ⟨by change 3*p+i<3*n; omega,?_⟩,?_⟩
    · apply A.slot_row.mpr
      rw [own,md]
      exact ⟨zn,⟨t,atRow⟩,rfl⟩
    · simp [names,own]
  have cost := A.raw_cost_bound (List.range n) List.nodup_range (G.rawEdges.map names) cover
  change _≤G.rawSize+2*n
  simpa only [List.length_map,List.length_range,G.size_edges] using cost

theorem touches_linear (n : Nat) (complete : ∀x,A.birth x<x→x<n) :
    ((List.range n).map (fun t=>(A.hits t).length)).sum≤scanCoefficient*n := by
  have a := A.touches_from_grid n complete
  have b := A.raw_linear n
  unfold scanCoefficient; rw [Nat.add_mul]; omega

end DequeUnder.Arm
