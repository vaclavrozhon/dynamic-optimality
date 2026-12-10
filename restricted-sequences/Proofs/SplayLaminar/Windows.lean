module
public import SplayLaminar.Routing
import Mathlib.Tactic

/-! The intermediate-date condition for actual occupied ranks is preserved
by routing, including when an equal routed piece is induced by two wholly
different original exact assignments. -/
@[expose] public section
namespace SplayLaminar
open Finset
noncomputable section

structure Windows (g : Nat) where
  active : Nat → Finset Band
  visited : Nat → Nat → Prop
  query : Nat → Nat → Prop
  valid : ∀t A, A∈active t → A.Valid g
  disjoint : ∀t A, A∈active t → ∀B, B∈active t → A.Joins B → A=B
  shrinks : ∀s t A B, s≤t → A∈active s → B∈active t → A.Joins B → B.Within A
  between : ∀s u t A B x, s<u → u<t → A∈active s → B∈active t → A.Joins B →
    B.Has x → visited u x → ∃C∈active u, B.Within C ∧ C.Within A
  virgin : ∀s t x A, s<t → query s x → A∈active t → ¬A.Has x

namespace Windows
variable {g : Nat} (H : Windows g) (M : Mesh g)

def Routed (k : Nat) (P : Band) (t : Nat) (X : Finset Nat) : Prop :=
  X.Nonempty ∧ ∃F∈H.active t,X=M.pieces F k P

theorem routed_source_unique {k t : Nat} {P F G : Band} {x : Nat}
    (fm : F∈H.active t) (gm : G∈H.active t) (a : M.Piece F k P x)
    (b : M.Piece G k P x) : F=G :=
  H.disjoint t F fm G gm (Band.joins_of_same (M.piece_has a) (M.piece_has b))

theorem routed_disjoint {k t : Nat} {P : Band} {X Y : Finset Nat}
    (xr : H.Routed M k P t X) (yr : H.Routed M k P t Y) {x : Nat}
    (xm : x∈X) (ym : x∈Y) : X=Y := by
  obtain ⟨_,F,fm,rfl⟩ := xr
  obtain ⟨_,G,gm,rfl⟩ := yr
  exact congrArg (fun A=>M.pieces A k P) (H.routed_source_unique M fm gm
    (mem_filter.1 xm).2 (mem_filter.1 ym).2)

theorem routed_shrinks {k s t : Nat} {P : Band} {X Y : Finset Nat}
    (st : s≤t) (xr : H.Routed M k P s X) (yr : H.Routed M k P t Y)
    {x : Nat} (xm : x∈X) (ym : x∈Y) : Y⊆X := by
  obtain ⟨_,F,fm,rfl⟩ := xr
  obtain ⟨_,G,gm,rfl⟩ := yr
  have left := (mem_filter.1 xm).2
  have right := (mem_filter.1 ym).2
  have gf := H.shrinks s t F G st fm gm (Band.joins_of_same (M.piece_has left) (M.piece_has right))
  intro y yh
  have py := (mem_filter.1 yh).2
  exact mem_filter.2 ⟨(mem_filter.1 yh).1,
    M.piece_between gf ⟨le_refl _,le_refl _⟩ py left.2.2.2.2⟩

theorem routed_between {k s u t : Nat} {P : Band} {X Y : Finset Nat}
    (su : s<u) (ut : u<t) (xr : H.Routed M k P s X) (yr : H.Routed M k P t Y)
    {x z : Nat} (xm : x∈X) (ym : x∈Y) (zm : z∈Y) (pos : H.visited u z) :
    ∃Z,H.Routed M k P u Z ∧ Y⊆Z ∧ Z⊆X := by
  obtain ⟨_,F,fm,rfl⟩ := xr
  obtain ⟨_,G,gm,rfl⟩ := yr
  have left := (mem_filter.1 xm).2
  have right := (mem_filter.1 ym).2
  have ov := Band.joins_of_same (M.piece_has left) (M.piece_has right)
  obtain ⟨B,bm,gb,bf⟩ := H.between s u t F G z su ut fm gm ov
    (M.piece_has (mem_filter.1 zm).2) pos
  have sub : M.pieces G k P ⊆ M.pieces B k P := by
    intro y mem
    exact mem_filter.2 ⟨(mem_filter.1 mem).1,M.piece_between gb bf
      (mem_filter.1 mem).2 left.2.2.2.2⟩
  refine ⟨M.pieces B k P,⟨⟨x,sub ym⟩,B,bm,rfl⟩,sub,?_⟩
  intro y mem
  exact mem_filter.2 ⟨(mem_filter.1 mem).1,M.piece_between bf ⟨le_refl _,le_refl _⟩
    (mem_filter.1 mem).2 left.2.2.2.2⟩

theorem routed_virgin {k s t x : Nat} {P : Band} {X : Finset Nat}
    (st : s<t) (q : H.query s x) (xr : H.Routed M k P t X) : x∉X := by
  obtain ⟨_,F,fm,rfl⟩ := xr
  intro mem
  exact H.virgin s t x F st q fm (M.piece_has (mem_filter.1 mem).2)

/-- A chosen child cell fits throughout the span of real dates with
physical positive visits in it. Its date-zero prehistory may be excluded. -/
theorem child_span {k s u t : Nat} {P B : Band} {X Y : Finset Nat}
    (su : s<u) (ut : u<t) (xr : H.Routed M k P s X) (yr : H.Routed M k P t Y)
    {a b z : Nat} (am : a∈X) (bm : b∈Y) (ca : M.cell (k+1) a=B)
    (cb : M.cell (k+1) b=B) (bz : B.Has z) (pos : H.visited u z) :
    ∃Z,H.Routed M k P u Z ∧ z∈Z := by
  have full {v : Nat} {D : Finset Nat} {x y : Nat} (r : H.Routed M k P v D)
      (mem : x∈D) (contains : (M.cell (k+1) x).Has y) : y∈D := by
    obtain ⟨_,F,_,rfl⟩ := r
    obtain ⟨mx,step,own,cover,allow⟩ := (mem_filter.1 mem).2
    have yg := contains.2.trans_le (M.valid _ x mx).2
    have same := M.const _ x y mx contains
    have pHas := Band.has_of_within contains (M.nested k x mx)
    have yp := (M.const k x y mx pHas).trans own
    exact mem_filter.2 ⟨mem_range.2 yg,yg,step,yp,same ▸ cover,allow⟩
  have zx := full xr am (ca ▸ bz)
  have zy := full yr bm (cb ▸ bz)
  obtain ⟨Z,rz,yz,_⟩ := H.routed_between M su ut xr yr zx zy zy pos
  exact ⟨Z,rz,yz zy⟩

#print axioms routed_between
#print axioms child_span
end Windows
end
end SplayLaminar
