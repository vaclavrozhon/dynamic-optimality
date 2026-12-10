import SplayLaminar.PacketEstimate

namespace SplayLaminar.Packet
/-- Successively tune the coarse FAR, first-cross, and fine calendars to
dyadic precision t cubed, t squared, and t respectively. -/
theorem log_bootstrap {t d c g q V R S J : Nat} (one:1≤d) (scales:d≤t)
    (coarse:t^3*R≤c*(t^3*(d*g+q)+V))
    (selected:t^2*S≤c*(t^2*d*(g+q+R)+V))
    (final_:t*J≤c*(t*d*(g+q+S)+t*R+V)) :
    t*J≤c*(c+1)^2*(t*d^3*g+t*d^2*q+V) := by
  let X:=t*d^3*g+t*d^2*q+V
  have tpos:0<t:=by omega
  have ds:d≤d^2 := by simpa using Nat.pow_le_pow_right one (show 1≤2 by decide)
  have dd:d≤d^3 := by simpa using Nat.pow_le_pow_right one (show 1≤3 by decide)
  have sq:d^2≤d^3:=Nat.pow_le_pow_right one (by decide)
  have tSq:d^2≤t^2:=Nat.pow_le_pow_left scales 2
  have Rbill : t*d^2*R≤c*X := by
    apply Nat.le_of_mul_le_mul_left (c:=t^2)
    · calc t^2*(t*d^2*R) = d^2*(t^3*R) := by ring
           _ ≤ d^2*(c*(t^3*(d*g+q)+V)) := Nat.mul_le_mul_left _ coarse
           _ = c*(t^3*(d^3*g+d^2*q)+d^2*V) := by ring
           _ ≤ c*(t^3*(d^3*g+d^2*q)+t^2*V) := by gcongr
           _ = t^2*(c*X) := by dsimp [X];ring
    · positivity
  have Sbill : t*d*S≤c*((c+1)*X) := by
    apply Nat.le_of_mul_le_mul_left (c:=t)
    · calc t*(t*d*S) = d*(t^2*S) := by ring
           _ ≤ d*(c*(t^2*d*(g+q+R)+V)) := Nat.mul_le_mul_left _ selected
           _ = c*(t*(t*d^2*g+t*d^2*q)+d*V+t*(t*d^2*R)) := by ring
           _ ≤ c*(t*(t*d^3*g+t*d^2*q)+t*V+t*(c*X)) := by gcongr
           _ = t*(c*((c+1)*X)) := by dsimp [X];ring
    · exact tpos
  have dR : t*R≤t*d^2*R := by
    have ge:1≤d^2:=Nat.one_le_pow _ _ one
    simpa using Nat.mul_le_mul_right R (Nat.mul_le_mul_left t ge)
  calc t*J ≤ c*(t*d*(g+q+S)+t*R+V) := final_
       _ = c*((t*d*g+t*d*q+V)+t*d*S+t*R) := by ring
       _ ≤ c*(X+c*((c+1)*X)+c*X) := Nat.mul_le_mul_left _
         (Nat.add_le_add (Nat.add_le_add (by dsimp [X];gcongr) Sbill) (dR.trans Rbill))
       _ = c*(c+1)^2*X := by ring

end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.log_bootstrap
