import SplayLaminar.PacketLogBootstrap

namespace SplayLaminar.Packet

/-- Combine the two directional contact ledgers and the projected arm on a
single actual time interval. The precision parameter is independent of its size. -/
theorem proper_log_estimate (t d U g q p V R S Z L fine ss us projected losses near J : Nat)
    (one : 1≤d) (scales : d≤t)
    (far : t^3*R≤t^3*(108*d*g+124*q+24*p)+2*V)
    (select : t^2*S≤t^2*((R+q)+2*((2*g+(R+q)+2)*(11*d)+3*q)+2*p)+2*V)
    (marks : Z≤2*S+1)
    (packet : t*L≤t*((2*g+Z+2)*(8*d)+3*q+p)+V)
    (fineFar : t*fine≤t*(36*d*(Z+1)+124*q+24*p)+2*V)
    (chosen : ss≤3*q+p+4*S+R) (quiet : us≤3*q+2*(2*g+Z+2)+p)
    (proj : projected≤2*L+us+ss) (arm : losses≤U*(2*Z+q+projected+fine))
    (roots : near≤q+us+ss+2*(losses+L)) (whole : J≤g+near+R) :
    let c:=2000*(U+1)
    t*J≤c*(c+1)^2*(t*d^3*(g+1)+t*d^2*(q+p+1)+V) := by
  let c:=2000*(U+1)
  have cBound : 2000≤c := by unfold c;omega
  apply log_bootstrap (g:=g+1) (q:=q+p+1) one scales
  · exact far.trans ((show t^3*(108*d*g+124*q+24*p)+2*V ≤
      2000*(t^3*(d*(g+1)+(q+p+1))+V) by ring_nf;omega).trans
      (Nat.mul_le_mul_right _ cBound))
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le one
    exact select.trans ((show _ ≤ 2000*(t^2*(1+j)*((g+1)+(q+p+1)+R)+V) by
      ring_nf;omega).trans (Nat.mul_le_mul_right _ cBound))
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le one
    let X:=t*(1+j)*((g+1)+(q+p+1)+S)+t*R+V
    have tZ:=Nat.mul_le_mul_left t marks
    have tdZ:=Nat.mul_le_mul_left (t*j) marks
    have tQ:t*q≤X:=by dsimp [X];ring_nf;omega
    have tG:t*g≤X:=by dsimp [X];ring_nf;omega
    have tR:t*R≤X:=by dsimp [X];ring_nf;omega
    have z:t*Z≤2*X:=by dsimp [X];ring_nf at tZ ⊢;omega
    have l:t*L≤40*X:=by dsimp [X];ring_nf at tZ tdZ packet ⊢;omega
    have f:t*fine≤150*X:=by dsimp [X];ring_nf at tZ tdZ fineFar ⊢;omega
    have sc:t*ss≤5*X:=by
      have h:=Nat.mul_le_mul_left t chosen
      dsimp [X];ring_nf at h ⊢;omega
    have uc:t*us≤10*X:=by
      have h:=Nat.mul_le_mul_left t quiet
      dsimp [X];ring_nf at h tZ ⊢;omega
    have pr:t*projected≤95*X:=by
      have h:=Nat.mul_le_mul_left t proj
      ring_nf at h ⊢;omega
    have loss:t*losses≤U*(250*X):=by
      calc t*losses ≤ t*(U*(2*Z+q+projected+fine)) := Nat.mul_le_mul_left _ arm
           _ = U*(t*(2*Z+q+projected+fine)) := by ring
           _ ≤ _ := Nat.mul_le_mul_left U (by ring_nf;omega)
    have n:=Nat.mul_le_mul_left t roots
    have all:=Nat.mul_le_mul_left t whole
    change t*J≤c*X
    unfold c
    ring_nf at n all loss ⊢
    omega

end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.proper_log_estimate
