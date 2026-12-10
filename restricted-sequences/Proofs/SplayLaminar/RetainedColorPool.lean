import SplayLaminar.RetainedColorBudget
import SplayLaminar.AtomPool

/-! Rank budgets summed over all retained atoms and an arbitrary set of actual
dates. A color of the finer partition is charged to exactly one coarser atom. -/
namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

theorem forkNames_subset (R : Finset Nat) : H.forkNames R ⊆ R := by
  intro y ym
  obtain ⟨q,_,split,rfl⟩ := H.forkNames_iff.1 ym
  exact split.1

theorem color_refines {D R : Finset Nat} (sub : D ⊆ R) {x y : Nat}
    (same : color R x = color R y) : color D x = color D y := by
  wlog order : x ≤ y generalizing x y
  · exact (this same.symm (Nat.le_of_not_ge order)).symm
  rcases order.eq_or_lt with rfl | lt
  · rfl
  have free (k : Nat) (lo : x ≤ k) (hi : k ≤ y) : k ∉ R := by
    intro mem
    by_cases equal : x = k
    · exact (color_strict lt (.inl (equal ▸ mem))).ne same
    · have first := color_strict (lt_of_le_of_ne lo equal) (.inr mem)
      have last := color_mono R hi
      omega
  have eq : D.filter (·<x) = D.filter (·<y) := by
    ext k
    simp only [mem_filter]
    exact ⟨fun a => ⟨a.1,a.2.trans lt⟩,fun a => ⟨a.1,
      lt_of_not_ge (fun lo => free k lo a.2.le (sub a.1))⟩⟩
  have nx : x ∉ D := fun m => free x le_rfl lt.le (sub m)
  have ny : y ∉ D := fun m => free y lt.le le_rfl (sub m)
  simp [color,prior,nx,ny,eq]

theorem refined_palette {D R : Finset Nat} (sub : D⊆R) (A : Finset Nat) :
    (∑c∈atoms D,((A.filter (fun x=>color D x=c)).image (color R)).card) =
    (A.image (color R)).card := by
  let P := fun c => (A.filter (fun x=>color D x=c)).image (color R)
  have dis : (atoms D : Set Nat).PairwiseDisjoint P := by
    intro c _ d _ ne
    apply Finset.disjoint_left.2
    intro v cv dv
    obtain ⟨x,xm,xe⟩ := mem_image.1 cv
    obtain ⟨y,ym,ye⟩ := mem_image.1 dv
    exact ne (((mem_filter.1 xm).2.symm.trans (color_refines sub (xe.trans ye.symm))).trans (mem_filter.1 ym).2)
  rw [←Finset.card_biUnion dis]
  congr 1
  ext v
  constructor
  · intro mem
    obtain ⟨c,_,cm⟩ := mem_biUnion.1 mem
    obtain ⟨x,xm,xe⟩ := mem_image.1 cm
    exact mem_image.2 ⟨x,(mem_filter.1 xm).1,xe⟩
  · intro mem
    obtain ⟨x,xm,rfl⟩ := mem_image.1 mem
    exact mem_biUnion.2 ⟨color D x,mem_range.2 (color_live D x),mem_image.2 ⟨x,mem_filter.2 ⟨xm,rfl⟩,rfl⟩⟩

def keptNames (R : Finset Nat) (i : Fin H.dates) :=
  if i.val∈H.rowsOf R then H.freshNames i.val else ∅

def keptWindow (R : Finset Nat) (W : Finset (Fin H.dates)) :=
  (W.filter (fun i=>i.val∈H.rowsOf R)).image Fin.val

theorem coarse_fiber (R : Finset Nat) (c : Nat) (i : Fin H.dates) :
    H.coarseNames R c i = (H.keptNames R i).filter (fun y=>color (H.forkNames R) y=c) := by
  by_cases kept : i.val∈H.rowsOf R <;> simp [coarseNames,keptNames,kept]

theorem fine_partition_of (R D : Finset Nat) (sub : H.forkNames R ⊆ D) (W : Finset (Fin H.dates)) :
    (∑c∈atoms (H.forkNames R),∑i∈W,H.fineSites R c (color D) i) =
    ∑i∈W,((H.keptNames R i).image (color D)).card := by
  rw [sum_comm]
  exact sum_congr rfl (fun i _=>by simp only [fineSites,H.coarse_fiber];exact refined_palette sub _)

theorem fine_partition (R : Finset Nat) (W : Finset (Fin H.dates)) :
    (∑c∈atoms (H.forkNames R),∑i∈W,H.fineSites R c (color R) i) =
    ∑i∈W,((H.keptNames R i).image (color R)).card := H.fine_partition_of R R (H.forkNames_subset R) W

private theorem rich_partition (R : Finset Nat) (i : Fin H.dates) :
    (∑c∈atoms (H.forkNames R),H.rich R c i) =
    ((H.keptNames R i).image (color (H.forkNames R))).card := by
  let D := H.forkNames R
  let A := H.keptNames R i
  have test (c : Nat) : H.rich R c i = if c∈A.image (color D) then 1 else 0 := by
    simp only [rich,H.coarse_fiber,filter_nonempty_iff,mem_image,D,A]
  simp_rw [test]
  rw [←card_filter]
  congr 1
  ext c
  simp only [mem_filter]
  exact and_iff_right_of_imp (fun h=>by obtain ⟨x,_,rfl⟩ := mem_image.1 h;exact mem_range.2 (color_live D x))

private theorem names_partition (R : Finset Nat) (i : Fin H.dates) :
    (∑c∈atoms (H.forkNames R),(H.coarseNames R c i).card) = (H.keptNames R i).card := by
  simp only [H.coarse_fiber]
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  exact filter_eq_self.2 (fun y _=>mem_range.2 (color_live (H.forkNames R) y))

theorem partners_partition (R : Finset Nat) (W : Finset (Fin H.dates)) :
    (∑c∈atoms (H.forkNames R), ∑i∈W,H.partnersAt R c i) ≤ H.historical (H.keptWindow R W) := by
  rw [sum_comm]
  unfold historical keptWindow
  rw [sum_image (fun _ _ _ _ e=>Fin.ext e),sum_filter]
  apply sum_le_sum
  intro i _
  simp only [partnersAt,H.coarse_fiber]
  rw [sum_fiberwise_of_maps_to (t:=atoms (H.forkNames R)) (s:=H.keptNames R i) (g:=color (H.forkNames R))
    (fun y _=>mem_range.2 (color_live (H.forkNames R) y)) (fun y=>H.physicalFee (i.val,y))]
  by_cases k : i.val∈H.rowsOf R
  · simpa [keptNames,k,physicalFee] using pairFee_bound (H.freshNames i.val) (fun x=>decide (H.old i.val x)) (H.frames i.val)
  · simp [keptNames,k]

theorem color_budgets_of (R A : Finset Nat) (subForks : H.forkNames R ⊆ A) (W : Finset (Fin H.dates)) (t : Nat) :
    (∑c∈atoms (H.forkNames R),H.colorBudget R c (color A) W t) ≤
    t^4*(4*A.card+2)+
    t^2*((∑i∈W,((H.keptNames R i).image (color (H.forkNames R))).card)+
      H.historical (H.keptWindow R W)+2*A.card+1)+∑i∈W,(H.keptNames R i).card := by
  let D := H.forkNames R
  have size : (atoms D).card ≤ 2*A.card+1 := by
    have s := card_le_card subForks
    simp only [atoms,card_range,D];omega
  have pal : (∑c∈atoms D,((H.originalAtom R c).image (color A)).card)≤2*A.card+1 := by
    rw [show (∑c∈atoms D,((H.originalAtom R c).image (color A)).card) =
        (H.allNames.image (color A)).card from refined_palette subForks _]
    have sub : H.allNames.image (color A) ⊆ atoms A := by
      intro i im
      obtain ⟨x,_,rfl⟩ := mem_image.1 im
      exact mem_range.2 (color_live A x)
    exact (card_le_card sub).trans_eq (card_range _)
  have dates : (∑c∈atoms D,∑i∈W,H.rich R c i) =
      ∑i∈W,((H.keptNames R i).image (color D)).card := by
    rw [sum_comm];exact sum_congr rfl (fun i _=>H.rich_partition R i)
  have names : (∑c∈atoms D,∑i∈W,(H.coarseNames R c i).card) = ∑i∈W,(H.keptNames R i).card := by
    rw [sum_comm];exact sum_congr rfl (fun i _=>H.names_partition R i)
  have partners := H.partners_partition R W
  change (∑c∈atoms D,_ ) ≤ _
  simp only [colorBudget,sum_add_distrib,←mul_sum,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,dates,names]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
    (Nat.mul_le_mul_left _ (by dsimp [D] at *;omega))) _

theorem color_budgets (R : Finset Nat) (W : Finset (Fin H.dates)) (t : Nat) :
    (∑c∈atoms (H.forkNames R),H.colorBudget R c (color R) W t) ≤
    t^4*(4*R.card+2)+
    t^2*((∑i∈W,((H.keptNames R i).image (color (H.forkNames R))).card)+
      H.historical (H.keptWindow R W)+2*R.card+1)+∑i∈W,(H.keptNames R i).card := H.color_budgets_of R R (H.forkNames_subset R) W t

#print axioms fine_partition
#print axioms color_budgets
end
end SplayLaminar.Preorder.Execution
