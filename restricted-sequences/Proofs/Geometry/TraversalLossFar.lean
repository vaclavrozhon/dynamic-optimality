import Geometry.TraversalLossFarOrder

/-! Census of transfers to a hanging daughter of a different receiving
piece, with at most two directions per genuine generating or receiving cell. -/
namespace DequeTraversal.Trace
open BinaryTree SplayTree SplayOrdinary SplayLaminar.Preorder SplayTraversal.Physical
open SplayLaminar.Preorder.Retained SplayLaminar.Preorder.Retained.Geometric Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n:Nat} {A : Trace n} {H : Execution}

private theorem far_census (G : A.StaticSchedule H) :
    (remote G).card ≤ 2*((remote G).image (fun s=>(s.reGroup G,s.donor))).card +
      2*((remote G).image (fun s=>(s.reGroup G,s.farPort G))).card := by
  suffices h : 1*(remote G).card ≤ 2*1*((remote G).image (fun s=>(s.reGroup G,s.donor))).card +
      2*(1*1)*((remote G).image (fun s=>(s.reGroup G,s.farPort G))).card +
        (∅ : Finset (Nat×A.Receipt)).card by simpa using h
  apply SplayLossRuns.group_sites (remote G) (∅ : Finset (Nat×A.Receipt))
    (Receipt.reGroup G) Receipt.donor (fun s=>s.val.2) (Receipt.farPort G) ?_
    (Receipt.group_order G) ?_ ?_ 1 (by decide)
  · intro i im j jm gg eq
    have C:=congrArg (fun p:Nat×Nat×Bool=>p.2.1) gg
    change i.nearPort G=j.nearPort G at C
    have a:=i.crosses G (mem_filter.mp im).2.1
    have b:=j.crosses G (mem_filter.mp jm).2.1
    have same:=Receipt.same_cut eq a.2.1 a.2.2.1 (C ▸ b.2.1) (C ▸ b.2.2.1)
    exact congrArg (Receipt.farPort G) same
  · intro i im j jm gg row label
    have d:=congrArg (fun p:Nat×Nat×Bool=>p.2.2) gg
    change i.facesLeft=j.facesLeft at d
    have s:=Receipt.far_shore G im (label ▸ (Receipt.far_info G jm).2.2.1)
    have t:=Receipt.far_shore G jm (label.symm ▸ (Receipt.far_info G im).2.2.1)
    apply Receipt.common_side row
    cases e:i.facesLeft
    · exact .inr ⟨s.2 e,t.2 (d.symm.trans e)⟩
    · exact .inl ⟨s.1 e,t.1 (d.symm.trans e)⟩
  · intro i im j jm k km v vm ij kj vj rij rkj _ before left right
    have near {s t:A.Receipt} (g:s.reGroup G=t.reGroup G) : s.nearPort G=t.nearPort G :=
      congrArg (fun p:Nat×Nat×Bool=>p.2.1) g
    let C:=i.nearPort G
    have I:=Receipt.near_info G im
    have K:=Receipt.near_info G km
    have V:=Receipt.near_info G vm
    let entry:Fin H.dates:=⟨(layout H).cut C,(trees H).entry I.1⟩
    have kC:k.nearPort G=C:=(near kj).trans (near ij).symm
    have vC:v.nearPort G=C:=(near vj).trans (near ij).symm
    have ht:i.donor<v.donor:=rij.trans_lt before
    have kt:A.Hit i.donor k.val.2:=by simpa only [rij,rkj] using k.gap.1
    have blocked:=A.sealed_before_entry G (g:=i.oldDate G) (k:=v.oldDate G) (entry:=entry)
      ht (show v.donor<(layout H).cut C from vC ▸ V.2.2.2) i.gap.1 kt
      ((trees H).ambient I.1 I.2.2.1) ((trees H).ambient I.1 (kC ▸ K.2.2.1)) left right
    exact False.elim (blocked v.gap.1)

private theorem far_rows (G : A.StaticSchedule H) :
    ((remote G).image (fun s=>(s.reGroup G,s.donor))).card ≤ 2*(A.cells H).card := by
  let code (p:(Nat×Nat×Bool)×Nat) : (Nat×Sum Nat Nat)×Bool := ((p.2,.inr p.1.2.1),p.1.2.2)
  have bound : ((remote G).image (fun s=>(s.reGroup G,s.donor))).card ≤
      ((A.cells H) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn code
    · rintro _ hp
      obtain ⟨s,sm,rfl⟩:=mem_image.mp hp
      have c:=s.old_cell G
      rw [s.external_cell G (mem_filter.mp sm).2.1] at c
      exact mem_product.mpr ⟨c,mem_univ _⟩
    · rintro _ hp _ hq eq
      obtain ⟨s,_,rfl⟩:=mem_image.mp hp
      obtain ⟨t,_,rfl⟩:=mem_image.mp hq
      have row:s.donor=t.donor:=congrArg (fun z=>(z.1.1 : Nat)) eq
      have port:s.nearPort G=t.nearPort G:=Sum.inr.inj (congrArg (fun z=>(z.1.2:Sum Nat Nat)) eq)
      have face:s.facesLeft=t.facesLeft:=congrArg Prod.snd eq
      have dates:s.oldDate G=t.oldDate G:=Fin.ext row
      have donor:s.giver G=t.giver G:=congrArg (layout H).owner dates
      exact Prod.ext (Prod.ext donor (Prod.ext port face)) row
  simpa only [card_product,card_univ,Fintype.card_bool,Nat.mul_comm] using bound

private theorem far_columns (G : A.StaticSchedule H) :
    ((remote G).image (fun s=>(s.reGroup G,s.farPort G))).card ≤
      2*∑j∈range (levels H),(A.armMarks H j).card := by
  let marks:=(range (levels H)).biUnion (A.armMarks H)
  let code (p:(Nat×Nat×Bool)×Nat) : (Nat×Nat)×Bool := ((p.1.1,p.2),p.1.2.2)
  have bound : ((remote G).image (fun s=>(s.reGroup G,s.farPort G))).card ≤
      (marks ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn code
    · rintro _ hp
      obtain ⟨s,sm,rfl⟩:=mem_image.mp hp
      have mark:=Receipt.far_mark G sm
      have m:(s.giver G,s.farPort G)∈marks:=mem_biUnion.mpr
        ⟨_,mem_range.mpr (within_levels H mark.2.1),(A.mem_armMarks H).mpr ⟨mark,rfl⟩⟩
      exact mem_product.mpr ⟨m,mem_univ _⟩
    · rintro _ hp _ hq eq
      obtain ⟨s,sm,rfl⟩:=mem_image.mp hp
      obtain ⟨t,tm,rfl⟩:=mem_image.mp hq
      have src:s.giver G=t.giver G:=congrArg (fun z=>(z.1.1 : Nat)) eq
      have dest:s.farPort G=t.farPort G:=congrArg (fun z=>(z.1.2 : Nat)) eq
      have face:s.facesLeft=t.facesLeft:=congrArg Prod.snd eq
      have sx:=(mem_filter.mp sm).2
      have tx:=(mem_filter.mp tm).2
      have port:s.nearPort G=t.nearPort G:=destination_branch_unique_of_rows H
        (i:=s.oldDate G) (j:=s.newDate G) (i':=t.oldDate G) (j':=t.newDate G)
        s.gap.2.2.1 t.gap.2.2.1 (G.subtree s.gap.1) (G.subtree s.gap.2.1)
        (G.subtree t.gap.1) (G.subtree t.gap.2.1) sx.1 tx.1 sx.2 tx.2 src dest
      exact Prod.ext (Prod.ext src (Prod.ext port face)) dest
  have fee:marks.card ≤ ∑j∈range (levels H),(A.armMarks H j).card := card_biUnion_le
  simp only [card_product,card_univ,Fintype.card_bool] at bound
  omega

theorem remote_card (G : A.StaticSchedule H) : (remote G).card ≤
    4*(A.cells H).card+4*∑j∈range (levels H),(A.armMarks H j).card := by
  have first:=far_census G
  have rows:=far_rows G
  have cols:=far_columns G
  omega

end
end DequeTraversal.Trace
