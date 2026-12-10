import SplayLaminar.RetainedColorWindow

/-! A fine partition of keys on an ancestor-closed set of true ordinary Splay
preorder rows, with one arbitrarily small fraction of physical volume.
The time window and the fine set may be chosen after the run. -/
namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open SplayLaminar.Packet
noncomputable section
variable (H:Execution)

theorem named_contacts (R D:Finset Nat) (W:Finset (Fin H.dates)) :
    (∑i∈W,((H.keptNames R i).image (color D)).card)=H.contacts D (H.keptWindow R W) := by
  unfold contacts keptWindow
  rw [sum_image (fun _ _ _ _ e=>Fin.ext e),sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases keep:i.val∈H.rowsOf R <;> simp [keptNames,keep]

theorem named_volume (R:Finset Nat) (W:Finset (Fin H.dates)) :
    (∑i∈W,(H.keptNames R i).card) ≤ H.rowCost (H.keptWindow R W) := by
  unfold rowCost keptWindow
  rw [sum_image (fun _ _ _ _ e=>Fin.ext e),sum_filter]
  apply sum_le_sum
  intro i _
  by_cases keep:i.val∈H.rowsOf R
  · simp only [keptNames,ite_eq_left keep,freshNames]
    exact (List.toFinset_card_le _).trans (List.length_filter_le ..)
  · simp [keptNames,keep]

theorem color_window {R D:Finset Nat} (closed:H.Closed R) (forks:H.forkNames R⊆D)
    (a b:Fin (H.dates+1)) (isolated:∀i∈during a b,i.val∈H.rowsOf R → H.word i∈D)
    (t:Nat) (pos:1 ≤ t) :
    let W:=H.keptWindow R (during a b)
    t*H.contacts D W ≤ retainedColorConstant*(t^4*(4*D.card+2)+
      t^2*(H.contacts (H.forkNames R) W+H.historical W+2*D.card+1)+H.rowCost W) := by
  let W:=during a b
  have marked:H.singleOn R W (color D):=by
    intro i im ki y _ eq
    have own:=isolated i im ki
    rcases lt_trichotomy y (H.word i) with lt|same|gt
    · exact ((color_strict lt (.inr own)).ne eq).elim
    · exact same
    · exact ((color_strict gt (.inl own)).ne eq.symm).elim
  have localBills:=sum_le_sum (s:=atoms (H.forkNames R)) (fun c _=>H.atom_color_window closed c a b (color D) (color_mono D) marked t pos)
  rw [←mul_sum,←mul_sum,H.fine_partition_of R D forks,H.named_contacts] at localBills
  have budget:=H.color_budgets_of R D forks W t
  rw [H.named_contacts] at budget
  exact localBills.trans (Nat.mul_le_mul_left _ (budget.trans
    (Nat.add_le_add_left (H.named_volume R W) _)))

def colorScale (e:Nat) := 4*(retainedColorConstant*e)^4+2*(retainedColorConstant*e)^2

/-- The row volume has coefficient one in the scaled estimate for every
requested absorption factor. All remaining coefficients are absolute once
that factor is fixed. -/
theorem color_absorb_uniform (e:Nat) (ep:1 ≤ e) : ∀(R D:Finset Nat),H.Closed R → H.forkNames R⊆D →
    ∀a b:Fin (H.dates+1),(∀i∈during a b,i.val∈H.rowsOf R → H.word i∈D) →
      let W:=H.keptWindow R (during a b)
      e*H.contacts D W ≤ colorScale e*(D.card+H.contacts (H.forkNames R) W+H.historical W+1)+H.rowCost W := by
  let C:=retainedColorConstant
  let t:=C*e
  have cp:1 ≤ C:=by dsimp only [C,retainedColorConstant];omega
  have tp:1 ≤ t:=Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.ne_of_gt cp) (Nat.ne_of_gt ep))
  intro R D closed forks a b isolated
  let W:=H.keptWindow R (during a b)
  let I:=H.contacts (H.forkNames R) W
  let P:=H.historical W
  have raw:=H.color_window closed forks a b isolated t tp
  change (C*e)*H.contacts D W ≤ C*(t^4*(4*D.card+2)+t^2*(I+P+2*D.card+1)+H.rowCost W) at raw
  rw [Nat.mul_assoc] at raw
  have divide:=Nat.le_of_mul_le_mul_left raw cp
  apply divide.trans (Nat.add_le_add_right ?_ _)
  have g:4*D.card+2 ≤ 4*(D.card+I+P+1):=by omega
  have p:I+P+2*D.card+1 ≤ 2*(D.card+I+P+1):=by omega
  have invoice:=Nat.add_le_add (Nat.mul_le_mul_left (t^4) g) (Nat.mul_le_mul_left (t^2) p)
  change _ ≤ (4*t^4+2*t^2)*(D.card+I+P+1)
  convert invoice using 1 <;> ring

theorem color_absorb (e:Nat) (ep:1 ≤ e) : ∃B:Nat,∀(R D:Finset Nat),H.Closed R → H.forkNames R⊆D →
    ∀a b:Fin (H.dates+1),(∀i∈during a b,i.val∈H.rowsOf R → H.word i∈D) →
      let W:=H.keptWindow R (during a b)
      e*H.contacts D W ≤ B*(D.card+H.contacts (H.forkNames R) W+H.historical W+1)+H.rowCost W :=
  ⟨colorScale e,H.color_absorb_uniform e ep⟩

theorem retained_window (R:Finset Nat) (closed:H.Closed R) (a b:Fin (H.dates+1)) (t:Nat) (pos:1 ≤ t) :
    let W:=H.keptWindow R (during a b)
    t*H.contacts R W ≤ retainedColorConstant*(t^4*(4*R.card+2)+
      t^2*(H.contacts (H.forkNames R) W+H.historical W+2*R.card+1)+H.rowCost W) :=
  H.color_window closed (H.forkNames_subset R) a b (fun _ _ keep=>(mem_filter.1 keep).2) t pos

#print axioms color_absorb
#print axioms retained_window
end
end SplayLaminar.Preorder.Execution
