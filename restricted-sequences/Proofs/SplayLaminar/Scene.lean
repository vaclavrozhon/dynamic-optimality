module
public import SplayLaminar.Project
public import SplayLaminar.Census
public import SplayLaminar.Layers
import Mathlib.Tactic

/-! Actual finite identifiers persist under nested spatial projections.
A visit identifier has an original date and a fine-label coordinate;
independent nonnegative weights count physical and historical charges.
The projected time history may have empty active intervals. -/
@[expose] public section
namespace SplayLaminar
open Finset Classical
noncomputable section

structure Scene (ι : Type*) [DecidableEq ι] where
  labels : Nat
  windows : Windows labels
  sites : Finset ι
  date : ι→Nat
  key : ι→Nat
  volume : ι→Nat
  partner : ι→Nat
  live : ∀z∈sites,key z<labels
  seen : ∀t x,windows.visited t x ↔ ∃z∈sites,date z=t ∧ key z=x

namespace Scene
variable {ι : Type*} [DecidableEq ι] (S : Scene ι)

def HasOwner (z : ι) : Prop := ∃F∈S.windows.active (S.date z),F.Has (S.key z)
def owner (z : ι) : Band := if h : S.HasOwner z then choose h else ⟨0,0⟩
def occupied : Finset ι := S.sites.filter S.HasOwner

theorem owner_spec {z : ι} (occ : z∈S.occupied) :
    S.owner z∈S.windows.active (S.date z) ∧ (S.owner z).Has (S.key z) := by
  have h := (mem_filter.1 occ).2
  simpa only [owner,dif_pos h] using choose_spec h

theorem owner_eq {z : ι} {F : Band} (occ : z∈S.occupied)
    (fm : F∈S.windows.active (S.date z)) (has : F.Has (S.key z)) : F=S.owner z :=
  S.windows.disjoint _ _ fm _ (S.owner_spec occ).1 (Band.joins_of_same has (S.owner_spec occ).2)

def qcells : Finset (Nat×Band) := S.occupied.image (fun z=>(S.date z,S.owner z))
def fine : Finset (Nat×Nat) := S.occupied.image (fun z=>(S.date z,S.key z))
def account : Accounts := ⟨S.qcells.card,∑z∈S.occupied,S.partner z,
    ∑z∈S.occupied,S.volume z,S.fine.card,S.labels⟩

theorem trivial_cost : S.account.cost≤S.account.labels*S.account.probes := by
  let D := S.qcells.image Prod.fst
  have sub : S.fine ⊆ D.product (range S.labels) := by
    intro p pm
    obtain ⟨z,occ,rfl⟩ := mem_image.1 pm
    apply mem_product.2
    refine ⟨mem_image.2 ⟨(S.date z,S.owner z),mem_image.2 ⟨z,occ,rfl⟩,rfl⟩,?_⟩
    exact mem_range.2 (S.live _ (mem_filter.1 occ).1)
  have bound := (card_le_card sub).trans_eq (card_product _ _)
  rw [card_range] at bound
  exact bound.trans ((Nat.mul_le_mul_right _ card_image_le).trans_eq (Nat.mul_comm _ _))

def reduce (M : Mesh S.labels) (k : Nat) (P : Band) : Scene ι where
  labels := (M.children k P).card
  windows := S.windows.project M k P
  sites := S.sites.filter (fun z=>M.cell k (S.key z)=P)
  date := S.date
  key := fun z=>M.label k (S.key z) P
  volume := S.volume
  partner := S.partner
  live := by
    intro z zm
    obtain ⟨mem,ps⟩ := mem_filter.1 zm
    exact M.index_lt (M.as_child (S.live z mem) ps)
  seen := by
    intro t i
    change (∃x, x<S.labels ∧ M.cell k x=P ∧ M.label k x P=i ∧ S.windows.visited t x) ↔ _
    constructor
    · rintro ⟨x,_,xp,code,h⟩
      obtain ⟨z,zm,d,hit⟩ := (S.seen _ _).1 h
      exact ⟨z,mem_filter.2 ⟨zm,hit ▸ xp⟩,d,hit ▸ code⟩
    · rintro ⟨z,zm,d,hit⟩
      obtain ⟨mem,ps⟩ := mem_filter.1 zm
      exact ⟨S.key z,S.live _ mem,ps,hit,(S.seen _ _).2 ⟨z,mem,d,rfl⟩⟩

theorem reduce_occupied (M : Mesh S.labels) (k : Nat) (P : Band) :
    (S.reduce M k P).occupied=S.occupied.filter (fun z=>M.Piece (S.owner z) k P (S.key z)) := by
  ext z
  constructor
  · intro inside
    obtain ⟨site,own⟩ := mem_filter.1 inside
    obtain ⟨zm,par⟩ := mem_filter.1 site
    obtain ⟨G,gm,has⟩ := own
    obtain ⟨F,fm,existsF,rfl⟩ := S.windows.pull_active M gm
    have real := M.local_hit (S.live _ zm) par has
    have occupied : z∈S.occupied := mem_filter.2 ⟨zm,F,fm,real⟩
    obtain ⟨w,wm⟩ := existsF
    have p := (mem_filter.1 wm).2
    have into := (M.local_has (M.as_child (S.live _ zm) par)).1 has
    have fx := S.owner_eq occupied fm real
    exact mem_filter.2 ⟨occupied,fx ▸ ⟨S.live _ zm,p.2.1,par,into,p.2.2.2.2⟩⟩
  · intro inside
    obtain ⟨occ,p⟩ := mem_filter.1 inside
    have site := (mem_filter.1 occ).1
    have f := S.owner_spec occ
    have x := S.key z
    have nonempty : (M.pieces (S.owner z) k P).Nonempty := ⟨_,mem_filter.2 ⟨mem_range.2 p.1,p⟩⟩
    have m : M.localBand k P (S.owner z)∈ S.windows.localActive M k P (S.date z) :=
      mem_image.2 ⟨S.owner z,mem_filter.2 ⟨f.1,nonempty⟩,rfl⟩
    refine mem_filter.2 ⟨mem_filter.2 ⟨site,p.2.2.1⟩,M.localBand k P (S.owner z),m,?_⟩
    exact (M.local_has (M.as_child p.1 p.2.2.1)).2 p.2.2.2.1

theorem reduce_owner (M : Mesh S.labels) {k : Nat} {P : Band} {z : ι}
    (mem : z∈(S.reduce M k P).occupied) :
    (S.reduce M k P).owner z=M.localBand k P (S.owner z) := by
  have raw := mem
  rw [S.reduce_occupied] at raw
  obtain ⟨occ,fit⟩ := mem_filter.1 raw
  have fm := (S.owner_spec occ).1
  have real : (M.pieces (S.owner z) k P).Nonempty :=
    ⟨_,mem_filter.2 ⟨mem_range.2 fit.1,fit⟩⟩
  exact ((S.reduce M k P).owner_eq mem
    (mem_image.2 ⟨S.owner z,mem_filter.2 ⟨fm,real⟩,rfl⟩)
    ((M.local_has (M.as_child fit.1 fit.2.2.1)).2 fit.2.2.2.1)).symm

#print axioms reduce
#print axioms reduce_occupied
end Scene
end
end SplayLaminar
