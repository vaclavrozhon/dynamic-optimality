module
public import Mathlib

/-! Five finite physical receipt classes in one fixed (level,slack) group.
Each site may have a distinct underlying code type: an actual site is
normally a (donor,slab) or (resident,slab) pair. The last-neighbor tariff
uses the resident alone. -/
@[expose] public section
namespace SplayAllAge

/-- A finite family with an explicit site budget and an actual fiber budget. -/
structure FiberReceipt {X : Type*} (entries : Finset X) (Site : Type*) [DecidableEq Site]
    (nSites maxFiber : ℕ) where
  sites : Finset Site
  code : X → Site
  occurs : ∀ x∈entries, code x∈sites
  occupied : sites.card ≤ nSites
  fiber : ∀ i∈sites, (entries.filter (fun x => code x=i)).card ≤ maxFiber

theorem FiberReceipt.card_bound {X S : Type*} [DecidableEq S] {E : Finset X}
    {n m : ℕ} (f : FiberReceipt E S n m) : E.card ≤ n*m := by
  have partition := Finset.sum_card_fiberwise_eq_card_filter E f.sites f.code
  have covered := Finset.filter_eq_self.mpr f.occurs
  rw [covered] at partition
  have bound := Finset.sum_le_sum f.fiber
  rw [partition] at bound
  simpa using bound.trans (show (∑ _i∈f.sites,m) ≤ n*m by
    simp [Nat.mul_le_mul_right _ f.occupied])

/-- A late old-owner site has at most k distinct z and, for each z,
at most k prior c. This combines those two independently checkable bounds. -/
theorem two_stage_fiber {X S : Type*} [DecidableEq S] (E : Finset X) (code : X → S)
    (names : Finset S) (k₁ k₂ : ℕ) (occurs : ∀ x∈E, code x∈names)
    (visible : names.card≤k₁) (multiplicity : ∀ z∈names, (E.filter (fun x=>code x=z)).card≤k₂) :
    E.card≤k₁*k₂ := (FiberReceipt.mk names code occurs visible multiplicity).card_bound

/-- The five disjointness-free receipt branches from the physical proof.
C is an absolute calendar coefficient. k+1 permits k=0 in this interface. -/
structure AllAgeGroup {X : Type*} [DecidableEq X] (good : Finset X)
    (Site Name : Type*) [DecidableEq Site] [DecidableEq Name] (C k K H : ℕ) where
  lateOld : Finset X
  paired : Finset X
  changedTag : Finset X
  lastNeighbor : Finset X
  transferred : Finset X
  cover : good ⊆ lateOld ∪ paired ∪ changedTag ∪ lastNeighbor ∪ transferred
  lateBill : FiberReceipt lateOld Site (C*(k+1)*K*H) ((k+1)^2)
  pairedBill : FiberReceipt paired Site (C*(k+1)*K*H) (k+1)
  changedBill : FiberReceipt changedTag Site (C*K*H) 2
  lastBill : FiberReceipt lastNeighbor Name H 2
  transferBill : FiberReceipt transferred Site (C*(k+1)*K*H) 4

theorem AllAgeGroup.good_bound {X S N : Type*} [DecidableEq X] [DecidableEq S] [DecidableEq N]
    {G : Finset X} {C k K H : ℕ} (a : AllAgeGroup G S N C k K H) (positive : 1≤C) (KP : 1≤K) :
    G.card ≤ (10*C)*(k+1)^3*K*H := by
  have l := a.lateBill.card_bound
  have m := a.pairedBill.card_bound
  have c := a.changedBill.card_bound
  have t := a.lastBill.card_bound
  have r := a.transferBill.card_bound
  have union := Finset.card_le_card a.cover
  have u1 := Finset.card_union_le a.lateOld a.paired
  have u2 := Finset.card_union_le (a.lateOld ∪ a.paired) a.changedTag
  have u3 := Finset.card_union_le (a.lateOld ∪ a.paired ∪ a.changedTag) a.lastNeighbor
  have u4 := Finset.card_union_le (a.lateOld ∪ a.paired ∪ a.changedTag ∪ a.lastNeighbor) a.transferred
  have p : H ≤ C*K*H := by
    have ck := Nat.mul_le_mul positive KP
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right H ck
  have tm := Nat.mul_le_mul_right 2 p
  nlinarith only [l,m,c,t,r,union,u1,u2,u3,u4,tm,
    Nat.zero_le (C*k*K*H), Nat.zero_le (C*k*k*K*H), Nat.zero_le (C*k*k*k*K*H)]

end SplayAllAge
