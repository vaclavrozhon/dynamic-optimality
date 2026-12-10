import SplayLaminar.SparseRetainedPool
import SplayLaminar.RetainedColorLog

/-! A finite sum over genuine retained colors preserves a single copy
of the actual local contact volume, even on a larger physical dictionary. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open Execution SplayLaminar.Packet
noncomputable section
variable (E:PartialExecution)

theorem mask_marked {R D:Finset Nat} {W:Finset (Fin E.dates)}
    (isolated:∀i∈W,i.val∈E.skeleton.rowsOf R → E.word i∈D) :
    E.maskSingle R W (color D) := by
  intro i im kept y _ eq
  have mark:=isolated i im kept
  rcases lt_trichotomy y (E.word i) with lt|same|gt
  · exact ((color_strict lt (.inr mark)).ne eq).elim
  · exact same
  · exact ((color_strict gt (.inl mark)).ne eq.symm).elim

theorem mask_sum_of_atoms {R D:Finset Nat} (forks:E.skeleton.forkNames R⊆D)
    (W:Finset (Fin E.dates)) (rates:ColorRates)
    (price:∀c∈atoms (E.skeleton.forkNames R),rates.den*(∑i∈W,E.maskSites R c (color D) i)≤
        rates.combined*E.maskBudget R c (color D) W rates) :
    rates.den*E.maskContacts R D W≤rates.combined*(rates.startup*(4*D.card+2)+
      rates.fee*(E.maskContacts R (E.skeleton.forkNames R) W+E.maskPartners R W+2*D.card+1)+E.maskVolume R W) := by
  have bound:=sum_le_sum price
  rw [←mul_sum,←mul_sum,E.mask_fine_partition R D forks W] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (E.mask_budgets R D forks W rates))

theorem mask_dyadic_absorb (J g I p V C e:Nat)
    (paid:∀h:Nat,2^h*J≤C*(2^h*(h+1)^3*(4*g+2)+2^h*(h+1)^2*(I+p+2*g+1)+V)) :
    let d:=Nat.clog 2 (C*e)+1
    e*J≤C*e*(d^3*(4*g+2)+d^2*(I+p+2*g+1))+V := by
  let h:=Nat.clog 2 (C*e)
  let t:=2^h
  let A:=(h+1)^3*(4*g+2)+(h+1)^2*(I+p+2*g+1)
  have margin:C*e≤t:=Nat.le_pow_clog (by decide) _
  have bound:t*J≤C*(t*A+V):=by simpa only [t,A,Nat.mul_add,Nat.mul_assoc] using paid h
  change e*J≤C*e*A+V
  apply Nat.le_of_mul_le_mul_left (c:=t)
  · calc t*(e*J)=e*(t*J):=by ring
         _≤e*(C*(t*A+V)):=Nat.mul_le_mul_left _ bound
         _=t*(C*e*A)+(C*e)*V:=by ring
         _≤t*(C*e*A)+t*V:=Nat.add_le_add_left (Nat.mul_le_mul_right _ margin) _
         _=_:=by ring
  · dsimp [t];positivity

#print axioms mask_sum_of_atoms
#print axioms mask_dyadic_absorb
end
end SplayLaminar.Preorder.PartialExecution
