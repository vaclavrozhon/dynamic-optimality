import Geometry.PartialGreedyRows
import TraversalOrdinal.SharpCertified

/-! Partial preorders on an arbitrary full starting dictionary. All
passive columns remain present during the actual rectangle completion.
Only the number of requested keys has a diagonal multiplier. -/
namespace DequeTraversal.DiagonalPrune.MWYZ
open DequeSplit DequeSplit.Fringe DequeSplit.ForkRecurrence DequeHeights
open DequeGeometry DequePathSearch SplayTree

theorem partial_price (F : Cut) (t : Int) (xs : List Int)
    (dim : xs.length=F.fine.size) (old : Below t xs) (B : Nat)
    (price : ∀(T : DequeSplit.Tree) E ys,T.size=F.high.size→T.branchCount=F.high.branchCount→
      ys.length=T.size→T.ordered→T.Fresh ys→T.genCost E ys 0≤B) :
    searchCost t xs (F.requests 0)≤19*F.fine.size+2*F.high.size+6*B := by
  let U:=F.tagged t
  let M:=t+F.high.size
  let C:=Ceilings.constant M
  have ud : xs.length=U.fine.size:=by simpa [U] using dim
  have uc : U.fine.ordered:=F.tag_ordered t
  have uf : U.fine.Fresh xs:=F.tag_fresh t xs old
  have incl : ∀row∈U.keptRows C xs 0,∀k∈row,k∈List.range F.fine.size := by
    intro row rm k km
    have range := (GenProjection.rows_ranks C U.fine xs 0 ud row (U.actual_rows C xs 0 rm) k km).2
    simpa [U] using range
  have indoor := U.retained_transfer C xs 0 (List.range F.fine.size) ud uc uf incl B
    (fun E ys fit fresh=>price U.high E ys (F.tagged_high_size _) (F.tagged_high_branches _) fit
      (U.high_ordered (U.coarse_ordered uc)) fresh)
  have actual : F.work t xs=U.retainedVolume C xs 0:=F.work_volume t M xs 0 dim old (by rfl)
  rw [←actual,List.length_range] at indoor
  obtain ⟨P,R,res⟩:=F.partial_return t [] xs [] dim (by simpa [dict] using old) (by simp [Guarded])
  have billed:=res.charged
  simp only [dict,List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,DequeBlocks.left_nil,Nat.add_zero] at billed
  omega

noncomputable def partialDiagonalPrice (b m : Nat) :=
  (DequeSplit.Tree.runCoefficient+1)*(1+3*rawPrice sharpSeedCoefficient)*
    amp (rawPrice sharpSeedCoefficient)^(alphaOmega b-1)*m

noncomputable def partialLevelPrice (j b m : Nat) :=
  (DequeSplit.Tree.runCoefficient+1)*(1+rawPrice sharpSeedCoefficient)*
    amp (rawPrice sharpSeedCoefficient)^j*(m+b*rows.row j b)

theorem partial_diagonal (F : Cut) (t : Int) (xs : List Int) (dim : xs.length=F.fine.size) (old : Below t xs) :
    searchCost t xs (F.requests 0) ≤19*F.fine.size+2*F.high.size+
      6*partialDiagonalPrice F.high.branchCount F.high.size := by
  apply partial_price F t xs dim old
  intro T E ys sz br fit ord fresh
  have pos : 1≤rawPrice sharpSeedCoefficient := by unfold rawPrice clockRawPrice;apply Nat.mul_pos <;> omega
  simpa only [partialDiagonalPrice,br,sz] using
    raw_diagonal rows (rawPrice sharpSeedCoefficient) pos sharp_certified_seed row_zero_small
      (fun b=>alphaOmega b-1) at_diagonal T E ys fit ord fresh

theorem partial_levels (F : Cut) (j : Nat) (t : Int) (xs : List Int)
    (dim : xs.length=F.fine.size) (old : Below t xs) :
    searchCost t xs (F.requests 0) ≤19*F.fine.size+2*F.high.size+
      6*partialLevelPrice j F.high.branchCount F.high.size := by
  apply partial_price F t xs dim old
  intro T E ys sz br fit ord fresh
  have pos : 1≤rawPrice sharpSeedCoefficient := by unfold rawPrice clockRawPrice;apply Nat.mul_pos <;> omega
  simpa only [partialLevelPrice,br,sz] using
    raw_all_levels rows (rawPrice sharpSeedCoefficient) pos sharp_certified_seed row_zero_small j T E ys fit ord fresh

theorem partial_history {G : History} {keys : List Int} {t c : Nat} (F : Cut)
    (dim : keys.length=F.fine.size) (run : HistoryRun G keys t (F.requests 0) c) :
    c≤19*F.fine.size+2*F.high.size+6*partialDiagonalPrice F.high.branchCount F.high.size ∧
    ∀j,c≤19*F.fine.size+2*F.high.size+6*partialLevelPrice j F.high.branchCount F.high.size := by
  have old : Below (Int.ofNat (t+1)) (keys.map (value G t)) := by
    rintro v m; obtain ⟨x,_,rfl⟩:=List.mem_map.mp m
    have := latest_le G t x
    change (latest G t x : Int)<((t+1 : Nat):Int);omega
  rw [←run.cost_eq]
  exact ⟨partial_diagonal F _ _ (by simpa using dim) old,
    fun j=>partial_levels F j _ _ (by simpa using dim) old⟩

theorem genuine_partial (start : SearchTree) (ord : start.Ordered) (F : Cut)
    (dim : start.inorder.length=F.fine.size) :
    ∃G c,∃ps : List (Nat×Int),SamePast start.height start.initialHistory G ∧
      HistoryRun G start.inorder start.height (F.requests 0) c ∧
      (∀j,start.height≤j→j ≤ start.height+F.high.size→Dictionary G j start.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧
      (c≤19*F.fine.size+2*F.high.size+6*partialDiagonalPrice F.high.branchCount F.high.size ∧
        ∀j,c≤19*F.fine.size+2*F.high.size+6*partialLevelPrice j F.high.branchCount F.high.size) ∧
      ∀j z,(j,z)∈ps ↔ start.height≤j ∧ j<start.height+F.high.size ∧ G.mark z j := by
  have valid : ∀i∈F.requests 0,i<start.inorder.length := by
    intro i m; simpa [dim] using (F.requests_range 0 i m).2
  obtain ⟨G,c,past,run,ds⟩:=realize_searches start.initialHistory start.height start.inorder
    (start.initial_dictionary ord) (F.requests 0) valid
  obtain ⟨ps,nd,fee,pts⟩:=run.mark_cardinality
  exact ⟨G,c,ps,past,run,by simpa using ds,nd,fee,partial_history F dim run,by simpa using pts⟩

#print axioms genuine_partial
end DequeTraversal.DiagonalPrune.MWYZ
