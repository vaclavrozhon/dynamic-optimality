import SplayLaminar.PacketPendingStep
import SplayLaminar.PacketSpacedDates

namespace SplayLaminar.Packet
open DequeSplay Finset
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)

def billGround (Y : Finset Nat) (date : Nat → Fin n) (i : Fin n) : Finset Nat :=
  if exists_ : ∃y∈Y,date y=i then (billAt Y date exists_).ground H else ∅

def billException (Y : Finset Nat) (date : Nat → Fin n) (i : Fin n) : Nat :=
  if exists_ : ∃y∈Y,date y=i then if (billAt Y date exists_).clean H then 0 else 1 else 0

/-- Complete first-event calendar of one physical packet. The exception
counts at most one genuine singleton contact per billed date. The volume
is the actual names in the contracting interval on the billed dates. -/
theorem bill_dates_bound {Y : Finset Nat} {date : Nat→Fin n} {f : Nat→Nat}
    (mono : Monotone f) (one : H.Singles f) (first : ∀y∈Y,H.First f y (date y))
    (same : ∀x∈Y,∀y∈Y,origin (H.state 0) f x=origin (H.state 0) f y)
    (quiet : ∀a∈Y,∀b∈Y,∀y,a≤y → y≤b → ∀i,y∉(H.step i).resetsAt f)
    (noSource : ∀a∈Y,∀b∈Y,∀y,a≤y → y≤b → ∀i,(H.step i).source≠some y)
    (cut : Nat) :
    (cut+1)*(Y.image date).card ≤
      (cut+1)*(3+3*(cut.log2+1)+∑i,H.billException Y date i)+∑i,(H.billGround Y date i).card := by
  apply spaced_dates_budget
  · intro i di
    have valid : ∃y∈Y,date y=i := mem_image.1 di
    let B:=billAt Y date valid
    have paid:=Eq.mp (congrArg (H.First f B.x) B.now) (first _ B.mark)
    have seen:=((H.step i).cross_neighbor (H.ordered _) f paid.hit).choose_spec.1.1
    rw [billGround,dif_pos valid]
    exact card_pos.2 ⟨B.x,mem_filter.2 ⟨seen,B.between _ B.mark B.now.ge⟩⟩
  · intro i di j dj ij
    have vi : ∃y∈Y,date y=i:=mem_image.1 di
    have vj : ∃y∈Y,date y=j:=mem_image.1 dj
    have step:=H.native_span_step mono one first same quiet noSource ij (billAt _ _ vi) (billAt _ _ vj)
    simp only [billGround,billException,dif_pos vi,dif_pos vj]
    exact ⟨step.1,fun zero=>step.2 (by simpa using zero)⟩

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.bill_dates_bound
