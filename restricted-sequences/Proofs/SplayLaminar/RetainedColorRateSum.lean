import SplayLaminar.RetainedColorRateWindow
import SplayLaminar.RetainedColorCertified

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (H:Execution)
private theorem rate_rich_partition (R : Finset Nat) (i : Fin H.dates) :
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

private theorem rate_names_partition (R : Finset Nat) (i : Fin H.dates) :
    (∑c∈atoms (H.forkNames R),(H.coarseNames R c i).card) = (H.keptNames R i).card := by
  simp only [H.coarse_fiber]
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  exact filter_eq_self.2 (fun y _=>mem_range.2 (color_live (H.forkNames R) y))

theorem color_budgets_of_at_rate (R A : Finset Nat) (subForks : H.forkNames R ⊆ A) (W : Finset (Fin H.dates)) (rates:ColorRates) :
    (∑c∈atoms (H.forkNames R),H.rateBudget R c (color A) W rates) ≤
    rates.startup*(4*A.card+2)+
    rates.fee*((∑i∈W,((H.keptNames R i).image (color (H.forkNames R))).card)+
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
    rw [sum_comm];exact sum_congr rfl (fun i _=>H.rate_rich_partition R i)
  have names : (∑c∈atoms D,∑i∈W,(H.coarseNames R c i).card) = ∑i∈W,(H.keptNames R i).card := by
    rw [sum_comm];exact sum_congr rfl (fun i _=>H.rate_names_partition R i)
  have partners := H.partners_partition R W
  change (∑c∈atoms D,_ ) ≤ _
  simp only [rateBudget,sum_add_distrib,←mul_sum,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,dates,names]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
    (Nat.mul_le_mul_left _ (by dsimp [D] at *;omega))) _

theorem color_window_at_rate {R D:Finset Nat} (closed:H.Closed R) (forks:H.forkNames R⊆D)
    (a b:Fin (H.dates+1)) (isolated:∀i∈during a b,i.val∈H.rowsOf R → H.word i∈D)
    (rates:ColorRates) :
    let W:=H.keptWindow R (during a b)
    rates.den*H.contacts D W ≤ rates.combined*(rates.startup*(4*D.card+2)+
      rates.fee*(H.contacts (H.forkNames R) W+H.historical W+2*D.card+1)+H.rowCost W) := by
  let W:=during a b
  have marked:H.singleOn R W (color D):=by
    intro i im ki y _ eq
    have own:=isolated i im ki
    rcases lt_trichotomy y (H.word i) with lt|same|gt
    · exact ((color_strict lt (.inr own)).ne eq).elim
    · exact same
    · exact ((color_strict gt (.inl own)).ne eq.symm).elim
  have localBills:=sum_le_sum (s:=atoms (H.forkNames R)) (fun c _=>H.atom_color_window_at_rate_at_rate closed c a b (color D) (color_mono D) marked rates)
  rw [←mul_sum,←mul_sum,H.fine_partition_of R D forks,H.named_contacts] at localBills
  have budget:=H.color_budgets_of_at_rate R D forks W rates
  rw [H.named_contacts] at budget
  exact localBills.trans (Nat.mul_le_mul_left _ (budget.trans
    (Nat.add_le_add_left (H.named_volume R W) _)))


end
end SplayLaminar.Preorder.Execution
