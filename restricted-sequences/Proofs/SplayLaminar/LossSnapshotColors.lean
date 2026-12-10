import Mathlib.Tactic

/-! Compress a ranked set carrying nonalternating labels. The coordinate
increases when crossing a first occurrence or stepping past a last occurrence. -/
namespace SplayLossRuns
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def NoAlternation (s : Finset Nat) (lab : Nat → Nat) : Prop :=
  ∀ {a b c d}, a ∈ s → b ∈ s → c ∈ s → d ∈ s → a < b → b < c → c < d →
    lab a = lab c → lab b = lab d → lab a = lab b

def firsts (s : Finset Nat) (lab : Nat → Nat) (x : Nat) :=
  (s.filter (fun y => y ≤ x)).image lab

def afterLast (s : Finset Nat) (lab : Nat → Nat) (x : Nat) :=
  (s.image lab).filter (fun c => ∀y∈s, lab y = c → y < x)

def code (s : Finset Nat) (lab : Nat → Nat) (x : Nat) : Nat :=
  (firsts s lab x).card + (afterLast s lab x).card

theorem firsts_mono (s : Finset Nat) (lab : Nat → Nat) : Monotone (firsts s lab) := by
  intro a b ab
  apply image_subset_image
  intro x hx
  obtain ⟨xm,xa⟩:=mem_filter.1 hx
  exact mem_filter.2 ⟨xm,xa.trans ab⟩

theorem afterLast_mono (s : Finset Nat) (lab : Nat → Nat) : Monotone (afterLast s lab) := by
  intro a b ab
  intro c cm
  obtain ⟨mem,early⟩:=mem_filter.1 cm
  exact mem_filter.2 ⟨mem,fun y hy eq => (early y hy eq).trans_le ab⟩

theorem code_mono (s : Finset Nat) (lab : Nat → Nat) : Monotone (code s lab) :=
  fun _ _ ab => Nat.add_le_add (card_le_card (firsts_mono s lab ab))
    (card_le_card (afterLast_mono s lab ab))

theorem code_strict {s : Finset Nat} {lab : Nat → Nat} (ok : NoAlternation s lab)
    {x y : Nat} (xm : x∈s) (ym : y∈s) (xy : x<y) (different : lab x≠lab y) :
    code s lab x < code s lab y := by
  have lsub := firsts_mono s lab xy.le
  have rsub := afterLast_mono s lab xy.le
  by_contra! fail
  have le₁:=card_le_card lsub
  have le₂:=card_le_card rsub
  unfold code at fail
  have lhs : firsts s lab x = firsts s lab y := eq_of_subset_of_card_le lsub (by omega)
  have rhs : afterLast s lab x = afterLast s lab y := eq_of_subset_of_card_le rsub (by omega)
  have early : lab y ∈ firsts s lab y := mem_image_of_mem _ (mem_filter.2 ⟨ym,le_rfl⟩)
  rw [←lhs] at early
  obtain ⟨a,am,ea⟩:=mem_image.1 early
  obtain ⟨am,ax⟩:=mem_filter.1 am
  have ax' : a<x := lt_of_le_of_ne ax (fun eq => different (eq ▸ ea))
  have no : lab x ∉ afterLast s lab x := by
    intro inside
    exact (lt_irrefl x) ((mem_filter.1 inside).2 x xm rfl)
  rw [rhs] at no
  have existsLate : ∃d∈s,lab d=lab x ∧ y ≤ d := by
    by_contra! all
    exact no (mem_filter.2 ⟨mem_image_of_mem _ xm,
      fun d dm eq => all d dm eq⟩)
  obtain ⟨d,dm,ed,yd⟩:=existsLate
  have yd' : y<d := lt_of_le_of_ne yd (fun eq=>different (ed.symm.trans (congrArg lab eq.symm)))
  exact different ((ok am xm ym dm ax' xy yd' ea ed.symm).symm.trans ea)

theorem code_label {s : Finset Nat} {lab : Nat → Nat} (ok : NoAlternation s lab)
    {x y : Nat} (xm:x∈s) (ym:y∈s) (same:code s lab x=code s lab y) :
    lab x=lab y := by
  by_contra ne
  rcases lt_trichotomy x y with lt | rfl | gt
  · exact (code_strict ok xm ym lt ne).ne same
  · exact ne rfl
  · exact (code_strict ok ym xm gt (Ne.symm ne)).ne same.symm

theorem codes_card (s:Finset Nat) (lab:Nat→Nat) :
    (s.image (code s lab)).card ≤ 2*(s.image lab).card := by
  let k := (s.image lab).card
  have subset : s.image (code s lab) ⊆ Icc 1 (2*k) := by
    intro t tm
    obtain ⟨y,ym,rfl⟩:=mem_image.1 tm
    have lo : (firsts s lab y).Nonempty :=
      ⟨lab y,mem_image_of_mem _ (mem_filter.2 ⟨ym,le_rfl⟩)⟩
    have a : (firsts s lab y).card ≤ k :=
      card_le_card (image_subset_image (filter_subset _ _))
    have b : (afterLast s lab y).card ≤ k := card_le_card (filter_subset _ _)
    have pos := card_pos.2 lo
    rw [mem_Icc]
    unfold code
    omega
  exact (card_le_card subset).trans (by simp [k])

end
end SplayLossRuns
#print axioms SplayLossRuns.code_label
