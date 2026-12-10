import SplayLaminar.PartialExecution
import SplayLaminar.Single

/-! Saturated physical spans of an incomplete schedule, including the
case of passive ranks inside every cell. -/
namespace SplayLaminar.Preorder.PartialExecution
open Finset Classical SplayTraversal.Fringe
noncomputable section
variable (H : PartialExecution)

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
  active : ∀i∈during start stop,∀y∈rowHits H.initial H.word i lo hi,SplayTraversal.Physical.InComponent H.word i y
  saturated : ∀i∈during start stop,∀y∈rowHits H.initial H.word i lo hi,(i.val,y)∈A
  visible : ∀z∈A,∀i : Fin H.dates,z.1=i.val → z.2∈rowHits H.initial H.word i lo hi

theorem primitive_span {D : Finset Nat} {F : Band} {A : Finset (Nat×Nat)}
    (s : (H.scene D).Single F A) (pop : A.Nonempty) :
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
  obtain ⟨tbOk,_,zbLive⟩:=H.sites_mem.1 (s.fits zb zbm).1
  have hb : b < H.dates := zbe ▸ tbOk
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
  have virgin (i : Fin H.dates) (early : i.val<b) : H.word i<lo ∨ hi<H.word i := by
    by_contra! hin
    have never:=s.virgin zb zbm i.val (show i.val<zb.1 from zbe.symm ▸ early) _ (span (H.word i) hin.1 hin.2)
    exact never ⟨i.isLt,rfl⟩
  let B : Fin H.dates:=⟨b,hb⟩
  have lastLive : SplayTraversal.Physical.InComponent H.word B zb.2 := by
    have eq : (⟨zb.1,tbOk⟩ : Fin H.dates)=B := Fin.ext zbe
    exact eq ▸ zbLive
  have active (i : Fin H.dates) (im : i∈during start stop) (y : Nat)
      (hit : y∈rowHits H.initial H.word i lo hi) : SplayTraversal.Physical.InComponent H.word i y := by
    obtain ⟨seen,low,high⟩:=(H.rowHits_iff ..).1 hit
    have last:=SplayTraversal.Physical.virgin_cell_at_end (cover zb zbm).1 (cover zb zbm).2.1
      lastLive virgin low high
    exact SplayTraversal.Physical.contained_future_hits H.initialBST H.present H.skeleton.avoids231
      H.skeleton.word_injective (show i<B from (during_mem.1 im).2) last seen
  refine ⟨⟨lo,hi,start,stop,min'_le K hi kh,ha,cover,span,virgin,active,?_,?_⟩⟩
  · intro i im y hit
    obtain ⟨startLe,stopGt⟩:=during_mem.1 im
    obtain ⟨seen,ran⟩:=(H.rowHits_iff ..).1 hit
    exact s.through za zam zb zbm (i.val,y) (H.site_row.2 ⟨seen,active i im y hit⟩) (span _ ran.1 ran.2)
      (show za.1 ≤ i.val from zae.symm ▸ startLe) (show i.val≤zb.1 from zbe.symm ▸ stopGt.le)
  · intro z zm i div
    obtain ⟨h,hit,_⟩:=H.sites_mem.1 (s.fits z zm).1
    have eq : (⟨z.1,h⟩ : Fin H.dates)=i := Fin.ext div
    exact (H.rowHits_iff ..).2 ⟨eq ▸ hit,(cover z zm).1,(cover z zm).2.1⟩

#print axioms primitive_span
end
end SplayLaminar.Preorder.PartialExecution
