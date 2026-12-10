import SplayLaminar.PacketCubic
import Mathlib.Tactic

namespace SplayLaminar.Packet

/-- Uniform arithmetic for the two applications of colored FAR, the two
physical population censuses, the sparse arm estimate and the full row
bill. All populations are those of one run. -/
theorem proper_estimate (t U g q p V R S Z L F fine ss us projected losses near J : Nat)
    (positive:1≤t) (far:(t^2)*R≤3*t^4*g+t^2*(7*q+p)+2*V)
    (select:2*t^2*S≤(2*g+1)*t^4+4*V+2*t^2*(R+q))
    (marks:Z≤2*S+1) (packet:2*t*L≤(2*g+Z+2)*t^2+4*V)
    (coarseFar:t*F≤3*t^2*g+t*(7*q+p)+2*V)
    (fineFar:t*fine≤3*t^2*(Z+1)+t*(7*q+p)+2*V)
    (chosen:ss≤3*q+p+4*S+R) (quiet:us≤3*q+2*(2*g+Z+2)+p)
    (proj:projected≤2*L+us+ss) (arm:losses≤U*(2*Z+q+projected+fine))
    (roots:near≤q+us+ss+2*(losses+L)) (whole:J≤g+near+F) :
    t*J≤(200*(U+1)*(200*(U+1)+1)^2)*(t^4*(g+1)+t^2*(q+p+1)+V) := by
  let c:=200*(U+1)
  have high:1≤t^2:=Nat.one_le_pow _ _ positive
  have tt:t≤t^2:=by simpa using Nat.pow_le_pow_right positive (show 1≤2 by decide)
  have cBound:200≤c:=by unfold c;omega
  apply cubic c t R S J (g+1) (q+p+1) V positive
  · apply far.trans
    calc
      _≤200*(t^4*(g+1)+t^2*(q+p+1)+V):=by ring_nf;omega
      _≤_:=Nat.mul_le_mul_right _ cBound
  · apply (show t^2*S≤2*t^2*S by nlinarith).trans (select.trans _)
    calc
      _≤200*(t^4*(g+1)+t^2*((q+p+1)+R)+V):=by ring_nf;omega
      _≤_:=Nat.mul_le_mul_right _ cBound
  · let X:=t^2*((g+1)+S)+t*((q+p+1)+R)+V
    have v:V≤X:=by unfold X;omega
    have tQ:t*q≤X:=by unfold X;ring_nf;omega
    have tP:t*p≤X:=by unfold X;ring_nf;omega
    have tR:t*R≤X:=by unfold X;ring_nf;omega
    have tg:t*g≤X:=by
      have e:=Nat.mul_le_mul_right g tt
      unfold X;ring_nf at *;omega
    have tS:t*S≤X:=by
      have e:=Nat.mul_le_mul_right S tt
      unfold X;ring_nf at *;omega
    have tZ:t*Z≤2*X:=by
      have e:=Nat.mul_le_mul_left t marks
      have eS:=Nat.mul_le_mul_right S tt
      unfold X;ring_nf at *;omega
    have nL:t*L≤4*X:=by
      have e:=Nat.mul_le_mul_left (t^2) marks
      unfold X;ring_nf at *;omega
    have nF:t*F≤7*X:=by unfold X;ring_nf at *;omega
    have nFin:t*fine≤7*X:=by
      have e:=Nat.mul_le_mul_left (t^2) marks
      unfold X;ring_nf at *;omega
    have nS:t*ss≤8*X:=by
      have e:=Nat.mul_le_mul_left t chosen
      have eS:=Nat.mul_le_mul_right S tt
      unfold X;ring_nf at *;omega
    have nU:t*us≤12*X:=by
      have e:=Nat.mul_le_mul_left t quiet
      have eS:=Nat.mul_le_mul_right S tt
      have eG:=Nat.mul_le_mul_right g tt
      have eZ:=Nat.mul_le_mul_left t marks
      unfold X;ring_nf at *;omega
    have nProj:t*projected≤28*X:=by
      have e:=Nat.mul_le_mul_left t proj
      ring_nf at e ⊢;omega
    have armCost:t*(2*Z+q+projected+fine)≤40*X:=by ring_nf;omega
    have nLoss:t*losses≤U*(40*X):=by
      calc
        _≤t*(U*(2*Z+q+projected+fine)):=Nat.mul_le_mul_left t arm
        _=U*(t*(2*Z+q+projected+fine)):=by ring
        _≤_:=Nat.mul_le_mul_left U armCost
    have raw:=Nat.mul_le_mul_left t roots
    have all:=Nat.mul_le_mul_left t whole
    change t*J≤c*X
    unfold c
    ring_nf at raw all nLoss ⊢
    omega

#print axioms proper_estimate
end SplayLaminar.Packet
