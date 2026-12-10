module
public import SplayLaminar.Scales
import Mathlib.Tactic

/-! Binary stage for the first row of the hierarchy. A parent sees at
most two genuine children, including the shortened last interval. -/
@[expose] public section
namespace SplayLaminar
open Finset
noncomputable section

def binaryDepth (g : Nat) := max 1 (Nat.clog 2 g)

def binaryGrid (g : Nat) : Mesh g where
  depth := binaryDepth g
  pos := (by decide : 0<1).trans_le (le_max_left _ _)
  cell := fun k x => box g (2^(Nat.clog 2 g-k)) x
  valid := fun _ _ xg => box_valid (Nat.two_pow_pos _) xg
  inside := fun _ _ xg => (box_has (Nat.two_pow_pos _)).2 ⟨xg,rfl⟩
  const := by
    intro k x y _ hy
    have eq := ((box_has (Nat.two_pow_pos _)).1 hy).2
    simp only [box,eq]
  root := by
    intro x xg
    have cap := Nat.le_pow_clog (by decide : 1<2) g
    have small := Nat.div_eq_of_lt (xg.trans_le cap)
    simp [box,small,Nat.min_eq_left cap]
  nested := fun _ _ xg=>box_nested xg (by omega)
  last := by
    intro x xg
    have cut : Nat.clog 2 g-binaryDepth g=0 := Nat.sub_eq_zero_of_le (le_max_right _ _)
    simp [cut,box,Nat.min_eq_right (by omega : x+1≤g)]

theorem binary_depth_scale (g : Nat) : (binaryGrid g).depth≤row 0 g := by
  rw [row_zero]
  exact max_le_max (by decide : 1≤cutoff) (le_refl _)

theorem binary_children (g k : Nat) (P : Band) : ((binaryGrid g).children k P).card≤2 := by
  let G := binaryGrid g
  by_cases empty : (G.children k P).Nonempty
  · obtain ⟨B,bm⟩ := empty
    obtain ⟨mem,kp⟩ := mem_filter.1 bm
    obtain ⟨x,xm,rfl⟩ := mem_image.1 mem
    have live := mem_range.1 xm
    rw [G.child_parent live] at kp
    subst P
    by_cases stop : Nat.clog 2 g≤k
    · have e : Nat.clog 2 g-k=0 := by omega
      have w := box_width g 1 x
      have s : (G.cell k x).hi-(G.cell k x).lo≤1 := by
        change (box _ (2^(_-k)) x).hi-(box _ (2^(_-k)) x).lo≤1
        simpa [e] using w
      exact (G.child_card_le.trans s).trans (by decide)
    · let e := Nat.clog 2 g-(k+1)
      let w := 2^e
      have wp : 0<w := Nat.two_pow_pos _
      have eq : Nat.clog 2 g-k=e+1 := by dsimp [e];omega
      let i := x/(w*2)
      let Q : Nat→Band := fun a=>⟨a*w,min g ((a+1)*w)⟩
      have sub : G.children k (G.cell k x) ⊆ {Q (2*i),Q (2*i+1)} := by
        intro B bm
        obtain ⟨cm,pc⟩ := mem_filter.1 bm
        obtain ⟨y,ym,rfl⟩ := mem_image.1 cm
        have yg := mem_range.1 ym
        rw [G.child_parent yg] at pc
        have hy := G.inside k y yg
        rw [pc] at hy
        change (box g (2^(Nat.clog 2 g-k)) x).Has y at hy
        rw [eq,pow_succ] at hy
        have q := ((box_has (by positivity)).1 hy).2
        change y/(w*2)=i at q
        rw [←Nat.div_div_eq_div_mul] at q
        have ei : y/w=2*i ∨ y/w=2*i+1 := by omega
        rcases ei with h|h
        · apply mem_insert.2; left;change Q (y/w)=Q (2*i);rw [h]
        · apply mem_insert.2; right;apply mem_singleton.2
          change Q (y/w)=Q (2*i+1);rw [h]
      exact (card_le_card sub).trans card_le_two
  · have eq : G.children k P=∅ := not_nonempty_iff_eq_empty.mp empty
    change (G.children k P).card≤2
    simp [eq]

#print axioms binary_children
end
end SplayLaminar
