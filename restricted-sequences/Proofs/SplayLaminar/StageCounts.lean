module
public import SplayLaminar.Routing
import Mathlib.Tactic

/-! Every child slab is charged at exactly one parent per level.
This statement includes the shortened last slab and intervals which
persist as single-child parents across several levels. -/
@[expose] public section
namespace SplayLaminar.Mesh
open Finset
noncomputable section
variable {g : Nat} (M : Mesh g)

def blocks (k : Nat) : Finset Band := (range g).image (M.cell k)
def parent (k : Nat) (B : Band) : Band := M.cell k B.lo
def children (k : Nat) (P : Band) : Finset Band :=
  (M.blocks (k+1)).filter (fun B=>M.parent k B=P)

theorem block_valid {k : Nat} {B : Band} (mem : B∈M.blocks k) : B.Valid g := by
  obtain ⟨x,xm,rfl⟩ := mem_image.1 mem
  exact M.valid k x (mem_range.1 xm)

theorem cell_at_lo {k : Nat} {B : Band} (mem : B∈M.blocks k) : M.cell k B.lo=B := by
  obtain ⟨x,xm,rfl⟩ := mem_image.1 mem
  have live := mem_range.1 xm
  exact M.const k x _ live ⟨le_refl _,(M.valid k x live).1⟩

theorem child_parent {k x : Nat} (live : x<g) : M.parent k (M.cell (k+1) x)=M.cell k x := by
  apply M.const k x _ live
  exact Band.has_of_within ⟨le_refl _,(M.valid (k+1) x live).1⟩ (M.nested k x live)

theorem parent_mem {k : Nat} {B : Band} (mem : B∈M.blocks (k+1)) :
    M.parent k B∈M.blocks k := by
  have v := M.block_valid mem
  exact mem_image.2 ⟨B.lo,mem_range.2 (v.1.trans_le v.2),rfl⟩

theorem child_within {k : Nat} {P B : Band} (mem : B∈M.children k P) : B.Within P := by
  obtain ⟨b,kp⟩ := mem_filter.1 mem
  obtain ⟨x,xm,rfl⟩ := mem_image.1 b
  have live := mem_range.1 xm
  rw [M.child_parent live] at kp
  exact kp ▸ M.nested k x live

theorem child_card_le {k : Nat} {P : Band} : (M.children k P).card ≤ P.hi-P.lo := by
  calc
    _ ≤ (Ico P.lo P.hi).card := card_le_card_of_injOn Band.lo
      (fun B bm=>by
        have v := M.block_valid (mem_filter.1 bm).1
        have inP := M.child_within bm
        exact mem_Ico.2 ⟨inP.1,v.1.trans_le inP.2⟩)
      (fun B bm C cm eq=>by
        have x := M.cell_at_lo (mem_filter.1 bm).1
        have y := M.cell_at_lo (mem_filter.1 cm).1
        exact x.symm.trans ((congrArg (M.cell (k+1)) eq).trans y))
    _ = _ := Nat.card_Ico _ _

theorem sum_arities (k : Nat) : ∑P∈M.blocks k, (M.children k P).card = (M.blocks (k+1)).card := by
  have eq := Finset.sum_fiberwise_of_maps_to (s:=M.blocks (k+1)) (t:=M.blocks k)
    (g:=M.parent k) (fun _ h => M.parent_mem h) (fun _=>1 : Band→Nat)
  simpa [children] using eq

theorem stage_by_max {k s : Nat} (F : Nat→Nat) (mono : Monotone F)
    (small : ∀P∈M.blocks k, P.hi-P.lo≤s) :
    (∑P∈M.blocks k, (M.children k P).card*F (M.children k P).card) ≤
        (M.blocks (k+1)).card * F s := by
  rw [←M.sum_arities k, Finset.sum_mul]
  exact Finset.sum_le_sum (fun P hp => Nat.mul_le_mul_left _ (mono (M.child_card_le.trans (small P hp))))

theorem fine_arity (k : Nat) : ∑B∈M.blocks k, (B.hi-B.lo) = g := by
  have eq := Finset.sum_fiberwise_of_maps_to (s:=range g) (t:=M.blocks k)
    (g:=M.cell k) (fun x h => mem_image_of_mem _ h) (fun _=>1 : Nat→Nat)
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Finset.card_range] at eq
  apply Eq.trans _ eq
  apply Finset.sum_congr rfl
  intro B mem
  have v := M.block_valid mem
  have same : (range g).filter (fun x=>M.cell k x=B) = Ico B.lo B.hi := by
    ext x
    simp only [mem_filter,mem_range,mem_Ico]
    constructor
    · rintro ⟨xg,eq⟩
      exact eq ▸ M.inside k x xg
    · intro here
      have xg := here.2.trans_le v.2
      refine ⟨xg,?_⟩
      obtain ⟨y,ym,rfl⟩ := mem_image.1 mem
      exact M.const k y x (mem_range.1 ym) here
  rw [same,Nat.card_Ico]

#print axioms sum_arities
#print axioms stage_by_max
#print axioms fine_arity
end
end SplayLaminar.Mesh
