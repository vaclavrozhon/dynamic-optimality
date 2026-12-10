import SplayLaminar.PacketLedger

/-! Compose the three fixed precision choices in the grouped proper
    arm. The coefficient is uniform in the precision and in the run. -/
namespace SplayLaminar.Packet

theorem polynomial (c t R S J g A V : Nat) (pos : 1≤t)
    (reset : t^4*R ≤ c*(t^8*g+t^4*A+V))
    (select : t^2*S ≤ c*(t^4*(g+R)+t^2*A+V))
    (charges : t*J ≤ c*(t^2*(g+S)+t*(A+R)+V)) :
    t*J ≤ (c*(c+1)^2)*(t^8*g+t^4*A+V) := by
  let Z:=t^8*g+t^4*A+V
  have r : t^4*R≤c*Z:=reset
  have a : t≤t^2 := by simpa using Nat.pow_le_pow_right pos (show 1≤2 by decide)
  have b : t^2≤t^4:=Nat.pow_le_pow_right pos (by decide)
  have d : t^4≤t^8:=Nat.pow_le_pow_right pos (by decide)
  have tR : t*R≤c*Z := (Nat.mul_le_mul_right _ (a.trans b)).trans r
  have small : t^4*g+t^2*A+V ≤ Z :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ d) (Nat.mul_le_mul_right _ b)) _
  have smaller : t^2*g+t*A+V ≤ Z :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (b.trans d)) (Nat.mul_le_mul_right _ (a.trans b))) _
  have s : t^2*S ≤ c*((c+1)*Z) := by
    apply select.trans (Nat.mul_le_mul_left _ ?_)
    rw [Nat.mul_add,Nat.add_mul]
    omega
  have bill : t^2*(g+S)+t*(A+R)+V ≤ (c+1)^2*Z := by
    rw [Nat.mul_add,Nat.mul_add]
    calc
      _ ≤ Z+c*((c+1)*Z)+c*Z := by omega
      _ = _ := by ring
  exact charges.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c bill)

#print axioms polynomial
end SplayLaminar.Packet
