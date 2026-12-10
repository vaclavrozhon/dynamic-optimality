import SplayLaminar.PacketPrecision

namespace SplayLaminar.Packet

/-- A first-cross participant charges an initial holder-color packet, even
when already classified vertices lie between its surviving virgin names.
Both upstream cutoffs may thus be the same square of the final cutoff. -/
theorem cubic (c t R S J g A V : Nat) (pos : 1≤t)
    (reset : t^2*R ≤ c*(t^4*g+t^2*A+V))
    (select : t^2*S ≤ c*(t^4*g+t^2*(A+R)+V))
    (charges : t*J ≤ c*(t^2*(g+S)+t*(A+R)+V)) :
    t*J ≤ (c*(c+1)^2)*(t^4*g+t^2*A+V) := by
  let Z:=t^4*g+t^2*A+V
  change t^2*R≤c*Z at reset
  have a:t≤t^2:=by simpa using Nat.pow_le_pow_right pos (show 1≤2 by decide)
  have b:t^2≤t^4:=Nat.pow_le_pow_right pos (by decide)
  have small:t^2*g+t*A+V≤Z:=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ b) (Nat.mul_le_mul_right _ a)) _
  have s:t^2*S≤c*((c+1)*Z):=by
    apply select.trans (Nat.mul_le_mul_left _ ?_)
    rw [Nat.mul_add,Nat.add_mul]
    dsimp [Z] at *;omega
  have r:t*R≤c*Z:=(Nat.mul_le_mul_right _ a).trans reset
  have bill:t^2*(g+S)+t*(A+R)+V≤(c+1)^2*Z:=by
    rw [Nat.mul_add,Nat.mul_add]
    calc
      _≤Z+c*((c+1)*Z)+c*Z:=by omega
      _=_:=by ring
  exact charges.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c bill)

end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.cubic
