module
public import SplayLaminar.Invoices
import Mathlib.Tactic

/-! The only geometric cost premise concerns one fixed contiguous range
through a saturated interval of real dates before its first query. -/
@[expose] public section
namespace SplayLaminar
open Finset Classical
noncomputable section

def ConvexOn {β : Type} (F : Band) (c : Nat→β) : Prop :=
  ∀ x y z,F.Has x → F.Has z → x≤y → y≤z → c x=c z → c y=c x

namespace Scene
variable {ι : Type*} [DecidableEq ι] (S : Scene ι)

structure Single (F : Band) (A : Finset ι) : Prop where
  valid : F.Valid S.labels
  fits : ∀z∈A,z∈S.sites ∧ F.Has (S.key z)
  through : ∀a∈A,∀b∈A,∀z∈S.sites,F.Has (S.key z) →
    S.date a≤S.date z → S.date z≤S.date b → z∈A
  virgin : ∀b∈A,∀t<S.date b,∀x,F.Has x → ¬S.windows.query t x

def Primitive (b : Nat) : Prop :=
  ∀ F A, S.Single F A → ∀ (β : Type) [DecidableEq β] (c : Nat→β), ConvexOn F c →
  ∀e, Fringe b e (A.image S.date).card (∑z∈A,S.partner z) (∑z∈A,S.volume z)
    (((Ico F.lo F.hi).image c).card) ((A.image (fun z=>(S.date z,c (S.key z)))).card)

theorem owner_valid {F : Band} (fm : F∈S.originals) : F.Valid S.labels := by
  obtain ⟨z,zm,rfl⟩ := mem_image.1 fm
  exact S.windows.valid _ _ (S.owner_spec zm).1

theorem owner_single {F : Band} (fm : F∈S.originals) : S.Single F (S.perOwner F) := by
  have spec {z : ι} (zm : z∈S.perOwner F) :
      F∈S.windows.active (S.date z) ∧ F.Has (S.key z) := by
    obtain ⟨zm,eq⟩ := mem_filter.1 zm
    exact eq ▸ S.owner_spec zm
  refine ⟨S.owner_valid fm,?_,?_,?_⟩
  · intro z zm
    exact ⟨(mem_filter.1 (mem_filter.1 zm).1).1,(spec zm).2⟩
  · intro a am b bm z zm has az zb
    suffices active : F∈S.windows.active (S.date z) by
      have occ : z∈S.occupied := mem_filter.2 ⟨zm,F,active,has⟩
      exact mem_filter.2 ⟨occ,(S.owner_eq occ active has).symm⟩
    rcases az.eq_or_lt with eq|atZ
    · rw [←eq];exact (spec am).1
    rcases zb.eq_or_lt with eq|zt
    · rw [eq];exact (spec bm).1
    obtain ⟨C,cm,fc,cf⟩ := S.windows.between _ _ _ F F _ atZ zt (spec am).1 (spec bm).1
      (Band.joins_of_same has has) has ((S.seen _ _).2 ⟨z,zm,rfl,rfl⟩)
    exact (Band.within_antisymm cf fc) ▸ cm
  · intro z zm t tz x hx q
    exact S.windows.virgin _ _ _ _ tz q (spec zm).1 hx

theorem perOwner_weight (pay : ι→Nat) :
    (∑F∈S.originals,∑z∈S.perOwner F,pay z)=∑z∈S.occupied,pay z :=
  sum_fiberwise_of_maps_to (fun z zm=>mem_image_of_mem _ zm) pay

theorem perOwner_dates :
    (∑F∈S.originals,((S.perOwner F).image S.date).card)=S.account.probes := by
  apply Eq.trans (sum_image_fibers S.occupied S.originals S.owner S.date
    (fun z zm=>mem_image_of_mem _ zm))
  have eq : (S.occupied.image (fun z=>(S.owner z,S.date z)))=S.qcells.image Prod.swap := by
    simp [qcells,image_image,Function.comp_def]
  rw [eq,card_image_of_injective _ Prod.swap_injective]
  rfl

theorem direct_fringe (M : Mesh S.labels) (b : Nat) (oracle : S.Primitive b) (e : Nat) :
    Fringe b e S.account.probes S.account.partners S.account.volume (4*S.labels*M.depth)
      (M.total (fun k P=>(S.reduce M k P).account.probes)) := by
  let count := fun F:Band => ((Ico F.lo F.hi).image (M.place F)).card
  have one (F : Band) (fm : F∈S.originals) :
      Fringe b e (((S.perOwner F).image S.date).card) (∑z∈S.perOwner F,S.partner z)
        (∑z∈S.perOwner F,S.volume z) (count F) (S.localDirect M F).card := by
    have vf := S.owner_valid fm
    have convex : ConvexOn F (M.place F) := by
      intro x y z hx hz xy yz eq
      have xv := hx.2.trans_le vf.2
      have zv := hz.2.trans_le vf.2
      have hy : F.Has y := ⟨hx.1.trans xy,yz.trans_lt hz.2⟩
      obtain ⟨k,P,p⟩ := M.piece_exists hx xv
      have loc := (M.place_iff hx xv).2 p
      have q := (M.place_iff hz zv).1 (eq.symm.trans loc)
      exact ((M.place_iff hy (hy.2.trans_le vf.2)).2 (M.piece_convex xy yz p q)).trans loc.symm
    have bill := oracle F (S.perOwner F) (S.owner_single fm) (Nat×Band) (M.place F) convex e
    have same : S.localDirect M F=(S.perOwner F).image (fun z=>(S.date z,M.place F (S.key z))) := by
      apply image_congr
      intro z zm
      simp only [destination,(mem_filter.1 zm).2]
    rwa [same]
  have each (F : Band) (fm : F∈S.originals) : count F≤M.pieceArity F := by
    let allowed := (range M.depth).biUnion (fun k=>(M.destinations F k).image (fun P=>(k,P)))
    have sub : (Ico F.lo F.hi).image (M.place F) ⊆ allowed := by
      intro u um
      obtain ⟨x,xm,rfl⟩ := mem_image.1 um
      have fit : F.Has x := mem_Ico.1 xm
      have p := M.place_spec fit (fit.2.trans_le (S.owner_valid fm).2)
      apply mem_biUnion.2 ⟨_,mem_range.2 p.2.1,?_⟩
      refine mem_image.2 ⟨_, ?_,Prod.mk.eta⟩
      apply mem_image.2 ⟨x,?_,p.2.2.1⟩
      exact mem_filter.2 ⟨mem_range.2 p.1,p.2.2.1 ▸ p⟩
    apply (card_le_card sub).trans
    exact (card_biUnion_le).trans (sum_le_sum (fun _ _=>card_image_le))
  have sizes := (sum_le_sum each).trans (M.hull_arity S.originals (fun _=>S.owner_valid)
    S.originals_laminar)
  have combined := sum_fringe S.originals b e _ _ _ _ _ _ _ _ _ one S.perOwner_dates.le
    (S.perOwner_weight S.partner).le (S.perOwner_weight S.volume).le sizes
  exact (Nat.cast_le.2 (S.direct_count M)).trans combined

#print axioms direct_fringe
end Scene
end
end SplayLaminar
