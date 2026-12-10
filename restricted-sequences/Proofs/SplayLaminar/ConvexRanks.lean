module
public import SplayLaminar.Single
import Mathlib.Tactic

/-! An arbitrary convex partition of a rank interval admits an order-preserving
integer encoding, including when its output type has no order at all. -/
@[expose] public section
namespace SplayLaminar
open Finset Classical
noncomputable section
variable {β : Type} [DecidableEq β] (F : Band) (c : Nat → β)

def prefixColors (k : Nat) := (Icc F.lo k).image c

def labelRank (k : Nat) := (prefixColors F c k).card

theorem prefixColors_mono : Monotone (prefixColors F c) := by
  intro a b ab
  exact image_mono c (Icc_subset_Icc_right ab)

theorem labelRank_mono : Monotone (labelRank F c) :=
  fun _ _ ab => card_le_card (prefixColors_mono F c ab)

theorem labelRank_ordered (hc : ConvexOn F c) {x z : Nat} (hx : F.Has x) (hz : F.Has z)
    (xz : x ≤ z) : labelRank F c x = labelRank F c z ↔ c x = c z := by
  have inc := prefixColors_mono F c xz
  constructor
  · intro eq
    have sets := eq_of_subset_of_card_le inc (show (prefixColors F c z).card ≤ _ from eq.ge)
    have last : c z ∈ prefixColors F c x := sets ▸ mem_image_of_mem _ (mem_Icc.2 ⟨hz.1,le_rfl⟩)
    obtain ⟨y,ym,hy⟩ := mem_image.1 last
    have bounds := mem_Icc.mp ym
    exact (hc y x z ⟨bounds.1,bounds.2.trans_lt hx.2⟩ hz bounds.2 xz hy).trans hy
  · intro eq
    apply congrArg Finset.card (subset_antisymm inc ?_)
    intro v vm
    obtain ⟨u,um,rfl⟩ := mem_image.1 vm
    have bounds := mem_Icc.mp um
    rcases le_total u x with ux|xu
    · exact mem_image_of_mem _ (mem_Icc.2 ⟨bounds.1,ux⟩)
    · rw [hc x u z hx hz xu bounds.2 eq]
      exact mem_image_of_mem _ (mem_Icc.2 ⟨hx.1,le_rfl⟩)

theorem labelRank_eq (hc : ConvexOn F c) {x z : Nat} (hx : F.Has x) (hz : F.Has z) :
    labelRank F c x = labelRank F c z ↔ c x = c z := by
  rcases le_total x z with h|h
  · exact labelRank_ordered F c hc hx hz h
  · simpa [eq_comm] using labelRank_ordered F c hc hz hx h

def decodeRank (k : Nat) : β :=
  if h : ∃ x, F.Has x ∧ labelRank F c x=k then c h.choose else c 0

theorem decodeRank_apply (hc : ConvexOn F c) {x : Nat} (hx : F.Has x) :
    decodeRank F c (labelRank F c x)=c x := by
  have h : ∃y,F.Has y ∧ labelRank F c y=labelRank F c x := ⟨x,hx,rfl⟩
  unfold decodeRank
  simp only [h, ↓reduceDIte]
  exact (labelRank_eq F c hc h.choose_spec.1 hx).1 h.choose_spec.2

theorem rank_count {α : Type} (S : Finset α) (key : α→Nat)
    (hc : ConvexOn F c) (inside : ∀a∈S,F.Has (key a)) :
    (S.image (fun a=>labelRank F c (key a))).card ≤ ((Ico F.lo F.hi).image c).card := by
  apply card_le_card_of_injOn (decodeRank F c)
  · rintro _ h
    obtain ⟨a,am,rfl⟩:=mem_image.1 h
    rw [decodeRank_apply F c hc (inside a am)]
    exact mem_image_of_mem _ (mem_Ico.2 (inside a am))
  · rintro _ hm _ hn eq
    obtain ⟨a,am,rfl⟩:=mem_image.1 hm
    obtain ⟨b,bm,rfl⟩:=mem_image.1 hn
    rw [decodeRank_apply F c hc (inside a am),decodeRank_apply F c hc (inside b bm)] at eq
    exact (labelRank_eq F c hc (inside a am) (inside b bm)).2 eq

#print axioms rank_count
end
end SplayLaminar
