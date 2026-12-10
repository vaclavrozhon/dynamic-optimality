module
public import SplayLaminar.Scene
import Mathlib.Tactic

/-! Finite cardinalities of occupied projections. Taking a many-to-one
image of an already identified pair can only decrease a direct invoice. -/
@[expose] public section
namespace SplayLaminar
open Finset Classical
noncomputable section

theorem sum_image_fibers {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (U : Finset β) (group : α→β) (code : α→γ)
    (lands : ∀a∈S,group a∈U) :
    ∑b∈U, ((S.filter (fun a=>group a=b)).image code).card =
      (S.image (fun a=>(group a,code a))).card := by
  let xs := S.image (fun a=>(group a,code a))
  have tag : ∀d∈xs,d.1∈U := by
    intro d dm
    obtain ⟨a,am,rfl⟩ := mem_image.1 dm
    exact lands _ am
  have allTags := sum_fiberwise_of_maps_to (s:=xs) (t:=U) (g:=Prod.fst) tag (fun _=>1 : β×γ→Nat)
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at allTags
  apply Eq.trans _ allTags
  apply sum_congr rfl
  intro b mb
  let G := (S.filter (fun a=>group a=b)).image code
  have eq : xs.filter (fun x=>x.1=b) = G.image (fun v=>(b,v)) := by
    ext d
    constructor
    · intro dm
      obtain ⟨inS,atb⟩ := mem_filter.1 dm
      obtain ⟨a,am,rfl⟩ := mem_image.1 inS
      change group a=b at atb
      exact mem_image.2 ⟨code a,mem_image.2 ⟨a,mem_filter.2 ⟨am,atb⟩,rfl⟩,by rw [atb]⟩
    · intro dm
      obtain ⟨v,vm,rfl⟩ := mem_image.1 dm
      obtain ⟨a,am,rfl⟩ := mem_image.1 vm
      obtain ⟨as,ab⟩ := mem_filter.1 am
      exact mem_filter.2 ⟨mem_image.2 ⟨a,as,by rw [ab]⟩,rfl⟩
  rw [eq]
  change G.card=(G.image (fun v=>(b,v))).card
  exact (card_image_of_injective _ (fun _ _ e=>congrArg Prod.snd e)).symm

theorem Mesh.total_locations {g : Nat} (M : Mesh g) {α : Type*} [AddCommMonoid α]
    (f : Nat→Band→α) : M.total f = ∑s∈M.locations,f s.1 s.2 := by
  unfold Mesh.total Mesh.locations
  rw [Finset.sum_biUnion]
  · apply sum_congr rfl
    intro k km
    rw [Finset.sum_image]
    intro _ _ _ _ eq
    exact congrArg Prod.snd eq
  · intro i im j jm neq
    apply disjoint_left.2
    intro s si sj
    obtain ⟨P,_,pi⟩ := mem_image.1 si
    obtain ⟨Q,_,qj⟩ := mem_image.1 sj
    exact neq (congrArg Prod.fst (pi.trans qj.symm))

namespace Scene
variable {ι : Type*} [DecidableEq ι] (S : Scene ι)

def destination (M : Mesh S.labels) (z : ι) := M.place (S.owner z) (S.key z)

theorem active_filter (M : Mesh S.labels) (k : Nat) (P : Band) :
    (S.reduce M k P).occupied=S.occupied.filter (fun z=>S.destination M z=(k,P)) := by
  rw [S.reduce_occupied]
  apply filter_congr
  intro a am
  exact (M.place_iff (S.owner_spec am).2 (S.live _ (mem_filter.1 am).1)).symm

theorem total_weight (M : Mesh S.labels) (pay : ι→Nat) :
    M.total (fun k P=>∑z∈(S.reduce M k P).occupied,pay z)=∑z∈S.occupied,pay z := by
  rw [M.total_locations]
  simp only [S.reduce_occupied]
  exact M.conserve S.occupied S.owner S.key pay
    (fun z zm=>⟨(S.owner_spec zm).2,S.live z (mem_filter.1 zm).1⟩)

theorem groups_eq {β : Type*} [DecidableEq β] (M : Mesh S.labels) (what : ι→β) :
    M.total (fun k P=>((S.reduce M k P).occupied.image what).card)=
      (S.occupied.image (fun z=>(S.destination M z,what z))).card := by
  rw [M.total_locations]
  simp only [S.active_filter,Prod.mk.eta]
  exact sum_image_fibers _ _ _ _ (fun z zm=>M.place_in (S.owner_spec zm).2
    (S.live _ (mem_filter.1 zm).1))

def originals : Finset Band := S.occupied.image S.owner

theorem originals_laminar : Laminar S.originals := by
  intro F fm G gm ov
  obtain ⟨x,xm,rfl⟩ := mem_image.1 fm
  obtain ⟨y,ym,rfl⟩ := mem_image.1 gm
  rcases le_total (S.date x) (S.date y) with step|step
  · exact Or.inr (S.windows.shrinks _ _ _ _ step (S.owner_spec xm).1 (S.owner_spec ym).1 ov)
  · exact Or.inl (S.windows.shrinks _ _ _ _ step (S.owner_spec ym).1 (S.owner_spec xm).1 ⟨ov.2,ov.1⟩)

def perOwner (F : Band) : Finset ι := S.occupied.filter (fun z=>S.owner z=F)
def localDirect (M : Mesh S.labels) (F : Band) : Finset (Nat×(Nat×Band)) :=
  (S.perOwner F).image (fun z=>(S.date z,S.destination M z))

theorem direct_count (M : Mesh S.labels) :
    M.total (fun k P=>(S.reduce M k P).account.probes) ≤
      ∑F∈S.originals,(S.localDirect M F).card := by
  let key := fun z:ι => (S.date z, M.localBand (S.destination M z).1 (S.destination M z).2 (S.owner z))
  let input := S.occupied.image (fun z=>(S.owner z,(S.date z,S.destination M z)))
  let convert := fun b:Band×(Nat×(Nat×Band)) => (b.2.2,(b.2.1,M.localBand b.2.2.1 b.2.2.2 b.1))
  have eq (k : Nat) (P : Band) : (S.reduce M k P).qcells=(S.reduce M k P).occupied.image key := by
    apply Finset.image_congr
    intro z zm
    have md := (mem_filter.1 (S.active_filter M k P ▸ zm)).2
    change ((S.date z),(S.reduce M k P).owner z) = _
    rw [S.reduce_owner M zm]
    simp only [key,md]
  calc
    _ = M.total (fun k P=>((S.reduce M k P).occupied.image key).card) := by
      unfold Mesh.total
      apply sum_congr rfl
      intro k _
      exact sum_congr rfl (fun P _=>congrArg Finset.card (eq k P))
    _ = (S.occupied.image (fun z=>(S.destination M z,key z))).card := S.groups_eq M _
    _ ≤ input.card := by
      have same : S.occupied.image (fun z=>(S.destination M z,key z))=input.image convert := by
        simp [input,convert,key,Finset.image_image,Function.comp_def]
      rw [same]
      exact card_image_le
    _ = _ := (sum_image_fibers S.occupied S.originals S.owner (fun z=>(S.date z,S.destination M z))
      (fun z zm=>mem_image_of_mem _ zm)).symm

#print axioms total_weight
#print axioms direct_count
end Scene
end
end SplayLaminar
