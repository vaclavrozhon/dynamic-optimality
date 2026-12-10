import SplayLaminar.PrimitiveSpan
import SplayLaminar.ConvexRanks
import Mathlib.Tactic

/-! Exact handling of the two partial boundaries and of original historical partners. -/
namespace SplayLaminar.Preorder.Execution
open Finset Classical SplayTraversal.Fringe
noncomputable section
variable {H : Execution} {D : Finset Nat} {F : Band} {A : Finset (Nat×Nat)}
variable (R : H.PrimitiveSpan D F A)

theorem PrimitiveSpan.probe_bill : (∑i∈during R.start R.stop,positive H.initial H.word i R.lo R.hi)
    ≤ (A.image Prod.fst).card := by
  let S:=during R.start R.stop
  let pos:=S.filter (fun i=>rowHits H.initial H.word i R.lo R.hi ≠ [])
  have count : (∑i∈S, positive H.initial H.word i R.lo R.hi)=pos.card := by
    unfold positive pos
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    split <;> simp [*]
  rw [←show S=during R.start R.stop from rfl,count]
  apply card_le_card_of_injOn Fin.val
  · intro i im
    obtain ⟨inside,nonempty⟩:=mem_filter.1 im
    obtain ⟨x,hit⟩:=List.exists_mem_of_ne_nil _ nonempty
    exact mem_image_of_mem Prod.fst (R.saturated i inside x hit)
  · exact fun _ _ _ _ e=>Fin.ext e

theorem PrimitiveSpan.partner_bill (s : (H.scene D H.physicalFee).Single F A) :
    (∑i∈during R.start R.stop,(receiptKeys H.initial H.word i R.lo R.hi).card) ≤ ∑z∈A,H.physicalFee z := by
  let xs:= fun t : Nat=>A.filter (fun z=>z.1=t)
  let amt:= fun t=>∑z∈xs t,H.physicalFee z
  have row (i : Fin H.dates) (im : i∈during R.start R.stop) :
      (receiptKeys H.initial H.word i R.lo R.hi).card≤amt i.val := by
    apply (H.receipts_le i R.lo R.hi ((xs i.val).image Prod.snd) ?_).trans_eq
    · unfold amt
      rw [sum_image]
      · apply sum_congr rfl
        intro z zm
        exact congrArg H.physicalFee (Prod.ext (mem_filter.1 zm).2.symm rfl)
      · intro x xm y ym eq
        exact Prod.ext ((mem_filter.1 xm).2.trans (mem_filter.1 ym).2.symm) eq
    · intro y hit
      exact mem_image.2 ⟨(i.val,y),mem_filter.2 ⟨R.saturated i im y hit,rfl⟩,rfl⟩
  calc
    _ ≤ ∑i∈during R.start R.stop,amt i.val := sum_le_sum row
    _ ≤ ∑i : Fin H.dates,amt i.val := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      exact sum_fiberwise_of_maps_to (s:=A) (g:=Prod.fst) (fun z zm=>
        mem_range.2 (H.mem_sites.1 (s.fits z zm).1).1) H.physicalFee

def PrimitiveSpan.code {β : Type} [DecidableEq β] (_R : H.PrimitiveSpan D F A)
    (c : Nat→β) (x : Nat) := labelRank F c (color D x)

theorem PrimitiveSpan.cell_bill {β : Type} [DecidableEq β] (c : Nat→β) (hc : ConvexOn F c)
    (s : (H.scene D H.physicalFee).Single F A) :
    (A.image (fun z=>(z.1,c (color D z.2)))).card ≤
      (∑i∈during R.start R.stop,(colors (R.code c) (rowHits H.initial H.word i R.lo R.hi)).card)+
      ((Ico F.lo F.hi).image c).card := by
  let row:=fun (i : Fin H.dates)=>(colors (R.code c) (rowHits H.initial H.word i R.lo R.hi)).image
    (fun k=>(i.val,decodeRank F c k))
  let main:=(during R.start R.stop).biUnion row
  let tail:=((Ico F.lo F.hi).image c).image (fun b=>(R.stop.val,b))
  have sub : (A.image (fun z=>(z.1,c (color D z.2))))⊆ main ∪ tail := by
    intro u um
    obtain ⟨z,zm,rfl⟩:=mem_image.1 um
    have hz:=R.covers z zm
    have fit : F.Has (color D z.2):=(s.fits z zm).2
    rcases hz.2.2.2.eq_or_lt with eq|lt
    · exact mem_union_right _ (mem_image.2 ⟨_,mem_image_of_mem _ (mem_Ico.2 fit),by rw [eq]⟩)
    · let i : Fin H.dates:=⟨z.1,(H.mem_sites.1 (s.fits z zm).1).1⟩
      apply mem_union_left _
      apply mem_biUnion.2 ⟨i,during_mem.2 ⟨hz.2.2.1,lt⟩,?_⟩
      apply mem_image.2 ⟨R.code c z.2,mem_image_of_mem _ (List.mem_toFinset.2 (R.visible z zm i rfl)),?_⟩
      exact Prod.ext rfl (decodeRank_apply F c hc fit)
  exact (card_le_card sub).trans (((card_union_le main tail)).trans (Nat.add_le_add
    (card_biUnion_le.trans (sum_le_sum (fun _ _=>card_image_le))) card_image_le))

#print axioms PrimitiveSpan.cell_bill
end
end SplayLaminar.Preorder.Execution
