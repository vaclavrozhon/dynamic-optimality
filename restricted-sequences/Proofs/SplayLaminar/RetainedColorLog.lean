import SplayLaminar.PacketMaxLog
import SplayLaminar.RetainedColorRateSum

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open SplayLaminar.Packet
noncomputable section

/-- The dyadic schedules used by both genuine proper arms and the first
virgin phase, at a common absolute precision. -/
def ColorRates.logarithmic (h:Nat) : ColorRates where
  den:=2^h
  startup:=2^h*(h+1)^3
  fee:=2^h*(h+1)^2
  factor:=logConstant
  positive:=Nat.one_le_pow _ _ (by decide)
  start:=by
    have one:1≤(h+1)^3:=Nat.one_le_pow _ _ (by omega)
    simpa using Nat.mul_le_mul_left (2^h) one
  ordinary:=by
    intro n hi lo a b T w P active f mono singles
    exact P.logarithmic active f mono singles h
  virgin:=by
    intro q p v g
    have lg:Nat.clog 2 (2^h)≤h:=Nat.clog_le_of_le_pow (Nat.le_refl _)
    have weighted:=Nat.mul_le_mul_left (4*2^h*g) (Nat.add_le_add_left lg 1)
    ring_nf at weighted ⊢
    omega

/-- True fine-cell census of any ancestor-closed retained mask, measured
on an arbitrary consecutive window of its underlying execution. -/
theorem color_log_window (H:Execution) {R D:Finset Nat} (closed:H.Closed R) (forks:H.forkNames R⊆D)
    (a b:Fin (H.dates+1)) (isolated:∀i∈during a b,i.val∈H.rowsOf R → H.word i∈D) (h:Nat) :
    let W:=H.keptWindow R (during a b)
    2^h*H.contacts D W ≤ (3*logConstant+17)*(2^h*(h+1)^3*(4*D.card+2)+
       2^h*(h+1)^2*(H.contacts (H.forkNames R) W+H.historical W+2*D.card+1)+H.rowCost W) :=
  H.color_window_at_rate closed forks a b isolated (ColorRates.logarithmic h)

/-- For a requested absorption factor the true historical mates, physical
volume, and the window all refer to the original execution. -/
theorem color_log_absorb (H:Execution) {R D:Finset Nat} (closed:H.Closed R) (forks:H.forkNames R⊆D)
    (a b:Fin (H.dates+1)) (isolated:∀i∈during a b,i.val∈H.rowsOf R → H.word i∈D) (e:Nat) :
    let W:=H.keptWindow R (during a b)
    let C:=3*logConstant+17
    let d:=Nat.clog 2 (C*e)+1
    e*H.contacts D W ≤ C*e*(d^3*(4*D.card+2)+d^2*(H.contacts (H.forkNames R) W+
        H.historical W+2*D.card+1))+H.rowCost W := by
  let W:=H.keptWindow R (during a b)
  let C:=3*logConstant+17
  let h:=Nat.clog 2 (C*e)
  let t:=2^h
  let A:=(h+1)^3*(4*D.card+2)+(h+1)^2*(H.contacts (H.forkNames R) W+H.historical W+2*D.card+1)
  have margin:C*e≤t:=Nat.le_pow_clog (by decide) _
  have raw:=H.color_log_window closed forks a b isolated h
  have bound:t*H.contacts D W≤C*(t*A+H.rowCost W):=by
    simpa only [W,C,t,A,Nat.mul_add,Nat.mul_assoc] using raw
  change e*H.contacts D W≤C*e*A+H.rowCost W
  apply Nat.le_of_mul_le_mul_left (c:=t)
  · calc t*(e*H.contacts D W)=e*(t*H.contacts D W):=by ring
         _ ≤ e*(C*(t*A+H.rowCost W)):=Nat.mul_le_mul_left _ bound
         _ = t*(C*e*A)+(C*e)*H.rowCost W:=by ring
         _ ≤ t*(C*e*A)+t*H.rowCost W:=Nat.add_le_add_left (Nat.mul_le_mul_right _ margin) _
         _ = _ := by ring
  · dsimp [t];positivity

end
end SplayLaminar.Preorder.Execution
#print axioms SplayLaminar.Preorder.Execution.color_log_window
#print axioms SplayLaminar.Preorder.Execution.color_log_absorb
