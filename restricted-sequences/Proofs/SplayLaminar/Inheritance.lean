module
public import SplayLaminar.Expansion
public import SplayLaminar.Lift
import Mathlib.Tactic

/-! The physical single-interval estimate is inherited by true temporal
projection. A spatial pullback of a consecutive label range preserves
its exact actual positive rows, fine colors, weights, and virginity. -/
@[expose] public section
namespace SplayLaminar
open Finset Classical
noncomputable section
namespace Scene
variable {ι : Type*} [DecidableEq ι] (S : Scene ι)

theorem primitive_reduce {b : Nat} (oracle : S.Primitive b) (M : Mesh S.labels)
    (k : Nat) (P : Band) : (S.reduce M k P).Primitive b := by
  intro U D single β inst c convex e
  obtain ⟨F,valid,fp,pm,exact_range⟩ := M.lift_range single.valid
  let loc := fun x=>M.label k x P
  have par {x : Nat} (fx : F.Has x) : M.cell k x=P := M.in_block pm (Band.has_of_within fx fp)
  have ucolor {x : Nat} (fx : F.Has x) : U.Has (loc x) :=
    (exact_range x (fx.2.trans_le valid.2) (par fx)).1 fx
  have fine : S.Single F D := by
    refine ⟨valid,?_,?_,?_⟩
    · intro z zm
      obtain ⟨site,atU⟩ := single.fits z zm
      obtain ⟨inS,equal⟩ := mem_filter.1 site
      exact ⟨inS,(exact_range _ (S.live _ inS) equal).2 atU⟩
    · intro a am v vm z zm fx az zv
      exact single.through a am v vm z (mem_filter.2 ⟨zm,par fx⟩) (ucolor fx) az zv
    · intro a am v ht x fx q
      exact single.virgin _ am _ ht _ (ucolor fx) ⟨x,fx.2.trans_le valid.2,par fx,rfl,q⟩
  have monotoneColor : ConvexOn F (c ∘ loc) := by
    intro x y z fx fz xy yz eq
    exact convex _ _ _ (ucolor fx) (ucolor fz) (M.label_mono P xy (yz.trans_lt (fz.2.trans_le valid.2)))
      (M.label_mono P yz (fz.2.trans_le valid.2)) eq
  have colors : (Ico F.lo F.hi).image (c ∘ loc) = (Ico U.lo U.hi).image c := by
    ext v
    constructor
    · intro inside
      obtain ⟨x,xm,rfl⟩ := mem_image.1 inside
      exact mem_image.2 ⟨loc x,mem_Ico.2 (ucolor (mem_Ico.1 xm)),rfl⟩
    · intro inside
      obtain ⟨i,im,rfl⟩ := mem_image.1 inside
      have ui : U.Has i := mem_Ico.1 im
      obtain ⟨B,bm,code⟩ := M.index_surj (ui.2.trans_le single.valid.2)
      have validB := M.block_valid (mem_filter.1 bm).1
      have live := validB.1.trans_le validB.2
      have atlo := M.child_at_lo bm
      have same : loc B.lo=i := by simpa only [loc,Mesh.label,atlo.2] using code
      have fm := (exact_range _ live atlo.1).2 (by change U.Has (loc B.lo);rw [same];exact ui)
      exact mem_image.2 ⟨B.lo,mem_Ico.2 fm,congrArg c same⟩
  have bill := oracle F D fine β (c ∘ loc) monotoneColor e
  rw [colors] at bill
  exact bill

def eligible (ι : Type*) [DecidableEq ι] (b : Nat) (I : Accounts) : Prop :=
  ∃S : Scene ι, S.account=I ∧ S.Primitive b

theorem has_bundles (ι : Type*) [DecidableEq ι] (b : Nat) : HasBundles (eligible ι b) b := by
  have make {I : Accounts} (h : eligible ι b I) (M : Mesh I.labels) :
      Nonempty (Bundle M b (eligible ι b)) := by
    obtain ⟨S,rfl,oracle⟩ := h
    exact ⟨S.makeBundle M b _ oracle (fun k _ P _=>
      ⟨S.reduce M k P,rfl,S.primitive_reduce oracle M k P⟩)⟩
  refine ⟨?_,fun _ h=>make h _,fun _ _ h=>make h _⟩
  rintro _ ⟨S,rfl,_⟩
  exact S.trivial_cost

#print axioms primitive_reduce
#print axioms has_bundles
end Scene
end
end SplayLaminar
