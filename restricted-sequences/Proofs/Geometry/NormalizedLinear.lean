import Geometry.NormalizedSlab
import Geometry.NormalizedGrid
import Geometry.FarVolume

/-! Linear bound for all true ordered-record scans on a completed
normalized receiving arm. The final result counts the literal contacts
returned by the physical strict-record update. -/

namespace DequeArm.Arm
open DequeGrid DequeRawCalendar
variable (A : DequeArm.Arm)

def slabPrice : Nat := 1+6*DequeRawSlab.Input.squareConstant

def rawCoefficient : Nat := 14+(6+2*DequeRawCalendar.Trace.price+3*slabPrice)

def scanCoefficient : Nat := rawCoefficient+2

private theorem list_le (xs : List Nat) (f g : Nat→Nat) (h : ∀x∈xs,f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun x hx=>h _ (List.mem_cons_of_mem _ hx)))

theorem full_far_mass (n : Nat) :
    (A.finiteGrid n).heightSum (fun x=>(A.fullFarDates x).length)≤n := by
  have each (x : Nat) (hx : x∈List.range n) :
      (A.fullFarDates x).length≤(A.farDates x n).length := by
    have nd : (A.fullFarDates x).Nodup := List.filter_sublist.nodup List.nodup_range
    apply nd.length_le_of_subset
    intro t ht
    have f := A.mem_fullFarDates.mp ht
    have xt := (A.far_live f).2
    exact A.farDates_mem.mpr ⟨Nat.lt_trans xt (List.mem_range.mp hx),f⟩
  exact Nat.le_trans (list_le (List.range n) _ _ each) (A.far_lifetime_volume _ List.nodup_range n)

/-- Uniform linear raw graph bound on the physical keys whose actual
deaths are below n, even in an otherwise unbounded normalized arm. -/
theorem raw_linear (n : Nat) : (A.finiteGrid n).rawSize≤rawCoefficient*n := by
  let G := A.finiteGrid n
  let s := A.rawCalendar n
  have rel (p : Nat) (_ : p<G.n) (z : Nat) (hz : z<G.n) : z∈G.row p↔A.raw.Adj p z := by
    exact (A.grid_row).trans (and_iff_right hz)
  have proof := s.linear slabPrice (by
    intro t pos
    have b := A.slabTurns G rel A.fullFarDates (fun _ _=>A.mem_fullFarDates) t pos
    change (G.turnSites (Grid.logHeight (fun x=>(A.fullFarDates x).length)) t).length≤slabPrice*(2^t+1)*(G.highKeys (Grid.logHeight (fun x=>(A.fullFarDates x).length)) t).length
    simpa only [slabPrice,Nat.mul_assoc] using b)
  have spend := Nat.mul_le_mul_left (6+2*DequeRawCalendar.Trace.price+3*slabPrice) (A.full_far_mass n)
  change G.rawSize≤14*n+(6+2*DequeRawCalendar.Trace.price+3*slabPrice)*G.heightSum (fun x=>(A.fullFarDates x).length) at proof
  unfold rawCoefficient; rw [Nat.add_mul]
  exact Nat.le_trans proof (Nat.add_le_add_left spend _)

/-- Complete normalized arm with at most n chronological operation rows.
The only horizon premise says that every genuine key has completed its
own deletion by the end of this trace. -/
theorem touches_linear (n : Nat) (complete : ∀x,A.birth x<x→x<n) :
    ((List.range n).map (fun t=>(A.hits t).length)).sum≤scanCoefficient*n := by
  have operations := A.touches_from_grid n complete
  have graph := A.raw_linear n
  unfold scanCoefficient; rw [Nat.add_mul]
  exact Nat.le_trans operations (Nat.add_le_add_right graph _)

/-- Two receiving arms may share a time axis and pay at most one extra
contact per true admission on it. -/
theorem pair_touches_linear (B : DequeArm.Arm) (n admissions : Nat) (admitted : admissions≤n)
    (left : ∀x,A.birth x<x→x<n) (right : ∀x,B.birth x<x→x<n) :
    ((List.range n).map (fun t=>(A.hits t).length)).sum+
      ((List.range n).map (fun t=>(B.hits t).length)).sum+admissions≤(2*scanCoefficient+1)*n := by
  have one := A.touches_linear n left
  have two := B.touches_linear n right
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

end DequeArm.Arm
