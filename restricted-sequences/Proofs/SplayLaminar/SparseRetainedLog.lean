import SplayLaminar.SparseRetainedLogKernel
import SplayLaminar.SparseRetainedRateWindow

/-! Unconditional sparse-word tariffs on any ancestor-closed retained mask,
for a subwindow selected after the original physical execution. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open Execution SplayLaminar.Packet
noncomputable section
variable (E:PartialExecution)

theorem mask_window_at_rate {R D:Finset Nat} (closed:E.skeleton.Closed R) (forks:E.skeleton.forkNames R⊆D)
    (a b:Fin (E.dates+1)) (isolated:∀i∈during a b,i.val∈E.skeleton.rowsOf R → E.word i∈D)
    (rates:ColorRates) :
    let W:=during a b
    rates.den*E.maskContacts R D W≤rates.combined*(rates.startup*(4*D.card+2)+rates.fee*(
      E.maskContacts R (E.skeleton.forkNames R) W+E.maskPartners R W+2*D.card+1)+E.maskVolume R W) := by
  by_cases pos:0<E.dates
  · apply E.mask_sum_of_atoms forks (during a b) rates
    intro c _
    exact E.mask_atom_colors_at_rate pos closed c a b (color D) (color_mono D) (E.mask_marked isolated) rates
  · have empty:E.dates=0:=Nat.eq_zero_of_not_pos pos
    have no:IsEmpty (Fin E.dates):=⟨fun i=>by have:=i.isLt;omega⟩
    have gone:during a b=∅:=Finset.eq_empty_iff_forall_notMem.2 (fun i _=>no.false i)
    simp [gone,maskContacts]

theorem mask_log_window {R D:Finset Nat} (closed:E.skeleton.Closed R) (forks:E.skeleton.forkNames R⊆D)
    (a b:Fin (E.dates+1)) (isolated:∀i∈during a b,i.val∈E.skeleton.rowsOf R → E.word i∈D) (h:Nat) :
    let W:=during a b
    2^h*E.maskContacts R D W≤(3*logConstant+17)*(2^h*(h+1)^3*(4*D.card+2)+2^h*(h+1)^2*(
      E.maskContacts R (E.skeleton.forkNames R) W+E.maskPartners R W+2*D.card+1)+E.maskVolume R W) :=
  E.mask_window_at_rate closed forks a b isolated (ColorRates.logarithmic h)

theorem mask_log_absorb {R D:Finset Nat} (closed:E.skeleton.Closed R) (forks:E.skeleton.forkNames R⊆D)
    (a b:Fin (E.dates+1)) (isolated:∀i∈during a b,i.val∈E.skeleton.rowsOf R → E.word i∈D) (e:Nat) :
    let W:=during a b
    let C:=3*logConstant+17
    let d:=Nat.clog 2 (C*e)+1
    e*E.maskContacts R D W≤C*e*(d^3*(4*D.card+2)+d^2*(
      E.maskContacts R (E.skeleton.forkNames R) W+E.maskPartners R W+2*D.card+1))+E.maskVolume R W :=
  mask_dyadic_absorb _ _ _ _ _ _ e (E.mask_log_window closed forks a b isolated)

#print axioms mask_window_at_rate
#print axioms mask_log_window
#print axioms mask_log_absorb
end
end SplayLaminar.Preorder.PartialExecution
