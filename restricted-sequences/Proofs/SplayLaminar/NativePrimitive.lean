import SplayLaminar.PrimitiveBill
import SplayLaminar.FringeScalar
import SplayLaminar.HistoryCertified
import Mathlib.Tactic

/-! The true ordinary traversal satisfies the tunable single-range estimate
on every saturated family of dated sites, for every convex label partition. -/
namespace SplayLaminar.Preorder.Execution
open Finset Classical SplayTraversal.Fringe SplayTree
noncomputable section
variable (H : Execution)

theorem native_primitive (D : Finset Nat) : (H.scene D H.physicalFee).Primitive 5 := by
  intro F A s β _ c hc e
  by_cases nonempty : A.Nonempty
  · obtain ⟨R⟩:=H.primitive_span s nonempty
    let U:=A.image Prod.snd
    let f:=R.code c
    let K:=2^(e+2)
    let nLabels:=((Ico F.lo F.hi).image c).card
    have has (i : Fin H.dates) : H.word i∈H.initial :=
      (H.same _).2 (request_in (H.row_mem i.isLt))
    have exhaustive : ∀y∈H.initial,∃i : Fin H.dates,H.word i=y := by
      intro y ym
      obtain ⟨t,tm,eq⟩:=H.query_date ((H.same _).1 ym)
      exact ⟨⟨t,tm⟩,eq⟩
    have onU : ∀y∈U,F.Has (color D y) := by
      intro y h
      obtain ⟨z,zm,rfl⟩:=mem_image.1 h
      exact (s.fits z zm).2
    have cols : (U.image f).card ≤ nLabels := rank_count F c U (color D) hc onU
    have setup : U.card≤A.card:=card_image_le
    have kpos : 0<K:=by dsimp [K];positivity
    have tar:=color_span_local H.word H.initialBST has exhaustive H.avoids231 H.word_injective R.ranks
      R.start R.stop R.times (fun i im=>R.virgin i (during_mem.1 im).2)
      (fun i im y hit=>virgin_future H.word exhaustive R.start R.stop R.virgin i im hit)
      f ((labelRank_mono F c).comp (color_mono D)) U
      (fun i im y hit=>mem_image_of_mem Prod.snd (R.saturated i im y hit)) K kpos
    have bill:=tar.trans (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left K (Nat.add_le_add (Nat.mul_le_mul_left 15 R.probe_bill)
        (Nat.mul_le_mul_left 2 (R.partner_bill s)))) (Nat.mul_le_mul_left 4 setup))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (4*K) cols)))
    have scalar:=fringe_from_scaled (e:=e) bill
    have cells:=R.cell_bill c hc s
    unfold Fringe at scalar ⊢
    change ((A.image (fun z=>(z.1,c (color D z.2)))).card:ℚ) ≤
      powFee 5*((A.image Prod.fst).card + (Nat.cast (∑z∈A,H.physicalFee z):ℚ))+
        err e*(Nat.cast (∑_∈A,(1:Nat)):ℚ)+powFee 5*(nLabels:ℚ)*(1+e)
    simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    exact (Nat.cast_le.2 cells).trans scalar
  · rw [not_nonempty_iff_eq_empty.1 nonempty]
    simp only [image_empty,card_empty,sum_empty,Fringe, Nat.cast_zero,add_zero, mul_zero,zero_add]
    positivity

/-- The only remaining premise is the outer expansion from occupied coarse
cells to native physical visits. -/
theorem full_after_fringe (a : Nat) (positive : 1≤H.dates)
    (expansion : H.rowCost H.allRows ≤ 2^a*(H.dates+H.dates+H.historical H.allRows+H.fullScene.account.cost)) :
    splay.sequence_cost H.initial H.word+H.dates ≤
      (2^((2*a+63)*alpha0 (2*H.allForks.card+1))*H.dates : Nat) :=
  H.full_after_history a 5 positive (H.native_primitive _) expansion

#print axioms native_primitive
#print axioms full_after_fringe
end
end SplayLaminar.Preorder.Execution
