import SplayLaminar.NativeReceipts
import SplayLaminar.Single
import SplayTraversal.FringeColorSpan
import Mathlib.Tactic

/-! A saturated set of physical sites equals its time/rank rectangle on
occupied rows. The final date may itself query the interval. -/
namespace SplayLaminar.Preorder.Execution
open Finset Classical SplayTraversal.Fringe
noncomputable section
variable (H : Execution)

structure PrimitiveSpan (D : Finset Nat) (F : Band) (A : Finset (Nat×Nat)) where
  lo : Nat
  hi : Nat
  start : Fin (H.dates+1)
  stop : Fin (H.dates+1)
  ranks : lo ≤ hi
  times : start ≤ stop
  covers : ∀z∈A, lo≤z.2 ∧ z.2≤hi ∧ start.val≤z.1 ∧ z.1 ≤ stop.val
  contained : ∀x,lo≤x → x≤hi → F.Has (color D x)
  virgin : ∀i : Fin H.dates,i.val<stop.val → H.word i<lo ∨ hi<H.word i
  saturated : ∀i∈during start stop,∀y∈rowHits H.initial H.word i lo hi,(i.val,y)∈A
  visible : ∀z∈A,∀i : Fin H.dates,z.1=i.val → z.2∈rowHits H.initial H.word i lo hi

theorem primitive_span {D : Finset Nat} {F : Band} {A : Finset (Nat×Nat)}
    (s : (H.scene D H.physicalFee).Single F A) (pop : A.Nonempty) :
    Nonempty (H.PrimitiveSpan D F A) := by
  let K := A.image Prod.snd
  let T := A.image Prod.fst
  have kn : K.Nonempty := pop.image _
  have tn : T.Nonempty := pop.image _
  let lo := K.min' kn
  let hi := K.max' kn
  let a := T.min' tn
  let b := T.max' tn
  have kl : lo∈K := min'_mem K kn
  have kh : hi∈K := max'_mem K kn
  have ta : a∈T := min'_mem T tn
  have tb : b∈T := max'_mem T tn
  obtain ⟨zl,zlm,zle⟩ := mem_image.1 kl
  obtain ⟨zh,zhm,zhe⟩ := mem_image.1 kh
  obtain ⟨za,zam,zae⟩ := mem_image.1 ta
  obtain ⟨zb,zbm,zbe⟩ := mem_image.1 tb
  have hb : b < H.dates := zbe ▸ (H.mem_sites.1 (s.fits zb zbm).1).1
  have ha : a≤b := min'_le T b tb
  let start : Fin (H.dates+1) := ⟨a,by omega⟩
  let stop : Fin (H.dates+1) := ⟨b,by omega⟩
  have span (x : Nat) (lx : lo≤x) (xh : x≤hi) : F.Has (color D x) := by
    have left : F.Has (color D lo) := zle ▸ (s.fits zl zlm).2
    have right : F.Has (color D hi) := zhe ▸ (s.fits zh zhm).2
    exact ⟨left.1.trans (color_mono D lx),(color_mono D xh).trans_lt right.2⟩
  have cover (z : Nat×Nat) (zm : z∈A) : lo≤z.2 ∧ z.2≤hi ∧ a≤z.1 ∧ z.1≤b :=
    ⟨min'_le K _ (mem_image_of_mem _ zm), le_max' K _ (mem_image_of_mem _ zm),
      min'_le T _ (mem_image_of_mem _ zm), le_max' T _ (mem_image_of_mem _ zm)⟩
  refine ⟨⟨lo,hi,start,stop,min'_le K hi kh,ha,cover,span,?_,?_,?_⟩⟩
  · intro i early
    change i.val<b at early
    by_contra! hin
    have never:=s.virgin zb zbm i.val (show i.val<zb.1 from zbe.symm ▸ early) _ (span (H.word i) hin.1 hin.2)
    exact never ⟨i.isLt,rfl⟩
  · intro i im y hit
    obtain ⟨startLe,stopGt⟩:=during_mem.1 im
    rw [H.row_hits_native] at hit
    obtain ⟨seen,ran⟩:=List.mem_filter.1 hit
    simp only [inRange,decide_eq_true_eq] at ran
    exact s.through za zam zb zbm (i.val,y) (H.mem_sites.2 ⟨i.isLt,seen⟩) (span _ ran.1 ran.2)
      (show za.1 ≤ i.val from zae.symm ▸ startLe) (show i.val≤zb.1 from zbe.symm ▸ stopGt.le)
  · intro z zm i div
    rw [H.row_hits_native]
    have hit:=(H.mem_sites.1 (s.fits z zm).1).2
    apply List.mem_filter.2
    exact ⟨div ▸ hit,decide_eq_true ⟨(cover z zm).1,(cover z zm).2.1⟩⟩

#print axioms primitive_span
end
end SplayLaminar.Preorder.Execution
