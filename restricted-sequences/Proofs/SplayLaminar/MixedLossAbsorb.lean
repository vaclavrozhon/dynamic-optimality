import SplayLaminar.MixedLossVolume

/-! Absorb the physical charges for a locally oriented preorder at fixed
integer sampling rates. D is a single absolute constant for the fine cells. -/
namespace SplayLaminar.Mixed

theorem absorb (n T L K J D : Nat)
    (visits : T ≤ 97*n+4*L)
    (raw : 16*L ≤ 16*n+6*16*K+4*(16*16)*J+T)
    (fine : 96*K ≤ D*n+T)
    (parents : 2048*J ≤ 2*2048*(1+2048)*n+2*T) :
    T ≤ (404+2048*2049+D)*n := by
  rw [Nat.add_mul]
  omega

end SplayLaminar.Mixed
