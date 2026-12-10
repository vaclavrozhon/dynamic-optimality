module
public import SplayLaminar.ForkWindows
public import SplayLaminar.Concrete
import Mathlib.Tactic

/-! Physical identifiers are exactly the date and fine physical key of a
real ordinary search-path visit. Density and the two census terms below
are established without assuming a traversal bound. -/
@[expose] public section
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset Classical
noncomputable section
variable (H : Execution)

def sites : Finset (Nat×Nat) :=
  (range H.dates).biUnion (fun t=>(H.atDate t).hits.toFinset.image (fun x=>(t,x)))

theorem mem_sites {t x : Nat} : (t,x)∈H.sites ↔ t<H.dates ∧ x∈(H.atDate t).hits := by
  simp [sites]

def scene (D : Finset Nat) (fee : Nat×Nat→Nat) : Scene (Nat×Nat) where
  labels := 2*D.card+1
  sites := H.sites
  date := Prod.fst
  key := fun z=>color D z.2
  windows := H.windows D
  partner := fee
  volume := fun _=>1
  live := fun x _=>color_live D x.2
  seen := by
    intro t i
    change (t<H.dates ∧ ∃x∈(H.atDate t).hits,color D x=i) ↔ _
    constructor
    · rintro ⟨td,x,hit,e⟩
      exact ⟨(t,x),H.mem_sites.2 ⟨td,hit⟩,rfl,e⟩
    · rintro ⟨⟨u,x⟩,mem,e,h⟩
      change u=t at e
      subst u
      exact ⟨(H.mem_sites.1 mem).1,x,(H.mem_sites.1 mem).2,h⟩

def kept (D : Finset Nat) := (range H.dates).filter (H.Positive D)
def rowCost (K : Finset Nat) := ∑t∈K,(H.atDate t).hits.length

theorem scene_active {D : Finset Nat} {fee : Nat×Nat→Nat} {z : Nat×Nat}
    (inside : z∈(H.scene D fee).occupied) :
    H.Positive D z.1 ∧ (H.scene D fee).owner z=hull D (H.row z.1) :=
  H.mem_active.1 ((H.scene D fee).owner_spec inside).1

theorem probes {D : Finset Nat} {fee : Nat×Nat→Nat} : (H.scene D fee).account.probes≤(H.kept D).card := by
  let S := H.scene D fee
  have allowed (p : Nat×Band) (mem : p∈S.qcells) :
      H.Positive D p.1 ∧ p.2=hull D (H.row p.1) := by
    obtain ⟨z,zm,rfl⟩ := mem_image.1 mem
    exact H.scene_active zm
  apply card_le_card_of_injOn Prod.fst
  · intro p pm
    have h := (allowed p pm).1
    exact mem_filter.2 ⟨mem_range.2 h.1,h⟩
  · intro p pm q qm eq
    apply Prod.ext eq
    exact (allowed p pm).2.trans ((congrArg (fun t=>hull D (H.row t)) eq).trans (allowed q qm).2.symm)

theorem kept_subset (D : Finset Nat) : H.kept D ⊆ range H.dates := filter_subset _ _

theorem volume {D : Finset Nat} {fee : Nat×Nat→Nat} {K : Finset Nat} (contain : H.kept D⊆K) :
    (H.scene D fee).account.volume≤H.rowCost K := by
  let S := H.scene D fee
  have subset : S.occupied ⊆ K.biUnion (fun t=>(H.atDate t).hits.toFinset.image (fun x=>(t,x))) := by
    intro z zm
    have pos := (H.scene_active zm).1
    have hit := (H.mem_sites.1 (mem_filter.1 zm).1).2
    exact mem_biUnion.2 ⟨z.1,contain (mem_filter.2 ⟨mem_range.2 pos.1,pos⟩),
      mem_image.2 ⟨z.2,List.mem_toFinset.2 hit,Prod.mk.eta⟩⟩
  change (∑_z∈S.occupied,1)≤_
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  exact (card_le_card subset).trans (card_biUnion_le.trans (sum_le_sum (fun _ _=>
    card_image_le.trans (List.toFinset_card_le _))))

theorem row_injective {s t : Nat} (hs : s<H.dates) (ht : t<H.dates)
    (eq : (H.row s).key=(H.row t).key) : s=t := by
  rcases lt_trichotomy s t with st|eqst|ts
  · exact False.elim ((H.after st ht).1 (eq ▸ request_key _))
  · exact eqst
  · exact False.elim ((H.after ts hs).1 (eq ▸ request_key _))

theorem kept_rows {D R : Finset Nat} (admits : ∀t,H.Positive D t→(H.row t).key∈R) :
    (H.kept D).card≤R.card := by
  apply card_le_card_of_injOn (fun t=>(H.row t).key)
  · intro t tm;exact admits _ (mem_filter.1 tm).2
  · intro s sm t tm eq
    exact H.row_injective (mem_range.1 (mem_filter.1 sm).1) (mem_range.1 (mem_filter.1 tm).1) eq

#print axioms scene
#print axioms volume
end
end SplayLaminar.Preorder.Execution
