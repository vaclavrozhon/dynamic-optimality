module
public import SplayLaminar.Certified
public import SplayLaminar.Inheritance
import all Solution.Ackermann

/-! The complete laminar reduction. The primary local hypothesis is a
single virgin-range estimate on the ORIGINAL visit identifiers only. -/
@[expose] public section
namespace SplayLaminar.Scene
open SplayTree Solution.Ackermann
noncomputable section
variable {ι : Type*} [DecidableEq ι] (S : Scene ι)

theorem retained {b : Nat} (physical : S.Primitive b) (a n h p d T : Nat)
    (labels : S.labels≤2*d+1) (queries : S.account.probes≤h) (old : S.account.partners≤p)
    (volume : S.account.volume≤T) (expand : T≤2^a*(n+h+p+S.account.cost)) :
    ∀j, T ≤ 2^(a+1)*n+2^(2*(a+BaseExponent b j+4))*(h+p+(d+1)*row j (2*d+1)) :=
  SplayLaminar.retained _ S.account b (has_bundles ι b) ⟨S,rfl,physical⟩ a n h p d T
    labels queries old volume expand

theorem named {b : Nat} (physical : S.Primitive b) (a c n h p d T : Nat)
    (positive : 1≤n) (hn : h≤n) (pn : p≤2^c*n) (dn : d≤n)
    (labels : S.labels≤2*d+1) (queries : S.account.probes≤h) (old : S.account.partners≤p)
    (volume : S.account.volume≤T) (expand : T≤2^a*(n+h+p+S.account.cost)) :
    T≤2^((2*a+4*b+c+40)*alpha0 (2*d+1))*n :=
  SplayLaminar.named _ S.account b (has_bundles ι b) ⟨S,rfl,physical⟩ a c n h p d T
    positive hn pn dn labels queries old volume expand

#print axioms retained
#print axioms named
end
end SplayLaminar.Scene
