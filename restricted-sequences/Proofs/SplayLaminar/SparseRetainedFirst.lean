import SplayLaminar.SparseRetainedPrices
import SplayTraversal.SparseColors

/-! Virgin phase in the original sparse physical dictionary. Its sampled
footprint, rank groups and cross-component partners are charged locally. -/
namespace SplayLaminar.Preorder.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open SplayLaminar.Preorder.PartialExecution.Retained
noncomputable section
variable (E:PartialExecution)

theorem queried_hit (i:Fin E.dates) : E.word i∈RealPath E i := by
  change E.word i∈visited (splaySeq E.initial E.word i.castSucc) (E.word i)
  rw [visited_native (seq_bst E.initialBST E.word _) (seq_member (E.present i) E.word _)]
  exact List.mem_append_right _ List.mem_cons_self

theorem mask_first_colors (pos:0<E.dates) {R:Finset Nat} (closed:E.skeleton.Closed R)
    (kept:(E.skeleton.rowsOf R).Nonempty) {c l h:Nat} (span:Retained.Span E R c l h)
    (a b:Fin (E.dates+1)) (ab:a≤b)
    (first:∀u∈E.skeleton.atomOwners R c,b.val≤u) (f:Nat→Nat) (mono:Monotone f)
    (W:Finset (Fin E.dates)) (AW:during a b⊆W) (rates:Execution.ColorRates) :
    rates.den*(∑i∈during a b,E.maskSites R c f i)≤16*E.maskBudget R c f W rates := by
  let A:=during a b
  let G:=E.maskOrigin R c
  let U:=A.biUnion (fun i=>(rowHits E.initial E.word i l h).toFinset)
  have live (i:Fin E.dates) (im:i∈A) (y:Nat) (col:color (E.skeleton.forkNames R) y=c) : Live E pos R c i.val y :=
    E.skeleton.before_first_own closed kept (fun u um=>(during_mem.1 im).2.le.trans (first u um))
      (projection_requested E pos y) ((E.project_color pos R y).symm.trans col)
  have names (i:Fin E.dates) (im:i∈A) (y:Nat) : y∈rowHits E.initial E.word i l h ↔ y∈E.maskNames R c i := by
    rw [E.rowHits_iff,E.mask_mem pos closed]
    exact and_congr_right (fun hit=>
      ⟨fun bounds=>live i im y ((span.2 _ (E.on_initial hit)).1 bounds),
       fun alive=>(span.2 _ (E.on_initial hit)).2 (color_at E pos alive)⟩)
  have outside (i:Fin E.dates) (im:i∈A) : E.word i<l ∨ h<E.word i := by
    by_contra! range
    have col:=(span.2 _ (E.present i)).1 range
    have alive:=live i im _ col
    have keep:=retained_row E pos closed alive (E.queried_hit i)
    have own:i.val∈E.skeleton.atomOwners R c:=mem_filter.2 ⟨keep,col⟩
    exact (during_mem.1 im).2.not_ge (first i own)
  have within (i:Fin E.dates) (im:i∈A) (y:Nat) (hit:y∈rowHits E.initial E.word i l h) : y∈U :=
    mem_biUnion.2 ⟨i,im,List.mem_toFinset.2 hit⟩
  have sub:U⊆G:=by
    intro y ym
    obtain ⟨i,im,hit⟩:=mem_biUnion.1 ym
    exact E.mask_origin ((names i im y).1 (List.mem_toFinset.1 hit))
  have raw:=sparse_color_span E.word E.initialBST E.present E.skeleton.word_injective span.1 a b ab
    outside (fun i im y hit=>E.mask_active ((names i im y).1 hit)) f mono U within rates.den rates.positive
  have fraction:U.card≤∑i∈A,(rowHits E.initial E.word i l h).length:=
    card_biUnion_le.trans (sum_le_sum (fun _ _=>List.toFinset_card_le _))
  obtain ⟨q,p,v⟩:=E.mask_inputs (fun _=>l) (fun _=>h) A W AW (fun i im y ym=>(names i im y).1 ym)
  have palette:=card_le_card (image_subset_image (f:=f) sub)
  have bill:=rates.virgin (∑i∈W,E.maskRich R c i) (∑i∈W,E.maskPaid R c i) (∑i∈W,(E.maskNames R c i).card) (G.image f).card
  rw [sum_congr rfl (fun i im=>E.mask_color_eq f i (names i im))] at raw
  exact raw.trans ((Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 15 q) (Nat.mul_le_mul_left 2 p)))
    (Nat.mul_le_mul_left 4 (fraction.trans v))) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ palette))).trans bill)
#print axioms mask_first_colors
end
end SplayLaminar.Preorder.PartialExecution
