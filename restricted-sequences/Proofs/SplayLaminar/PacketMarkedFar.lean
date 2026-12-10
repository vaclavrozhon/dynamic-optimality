import SplayLaminar.PacketFarVolume
import SplayLaminar.GapFarColors

/-! The same physical exterior history pays the projections induced by
every set of marked gaps, regardless of how large the original tree is. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayLaminar.GapProjection
noncomputable section
attribute [local instance] Classical.propDecidable

theorem far_names_contacts (m : Matching) : farNames m=contacts m := by
  induction m with
  | done t => rfl
  | single x t m ih => change x::farNames m=x::contacts m;rw [ih]
  | pair x t y u m ih => change x::y::farNames m=x::y::contacts m;rw [ih]

namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}

def markedFar (Z : Finset Nat) : SweepRow hi l l' t u → Nat
  | .far _ m => farCost Z m
  | _ => 0

theorem markedFar_le (r : SweepRow hi l l' t u) (ord : t.Ordered) (Z : Finset Nat) :
    r.markedFar Z ≤ (colors (fineColor Z) r.farVisits).card := by
  cases r with
  | idle => exact Nat.zero_le _
  | own => exact Nat.zero_le _
  | far m =>
    have eq : ((contacts m).map (fineColor Z)).toFinset = (contacts m).toFinset.image (fineColor Z) := by
      ext v
      simp
    simpa [markedFar,far_names_contacts,farVisits,colors,eq] using far_fine_colors Z m ord

end SweepRow

namespace Sweep
variable {n hi : Nat}

theorem charged_far_bill {lo : Fin (n+1)→Nat} {a b : Fin (n+1)} {T : BinaryTree Nat} {w : Fin n→Nat}
    (P : Proper T w lo hi a b) (H : Sweep n hi) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (f : Nat→Nat) (mono : Monotone f) (C : Finset Nat) (cover : ∀y∈(H.state 0).inorder,f y∈C) (K : Nat) :
    (K+1)*(∑i,(H.step i).chargedFar f) ≤ (K+1)*(3*(C.card*K)+7*H.positives+H.farFees T w)+2*H.farVolume :=
  (Nat.mul_le_mul_left _ (H.resets_le_colors f mono)).trans (H.far_bill P cuts real f mono C cover K)

theorem fine_far_bill {lo : Fin (n+1)→Nat} {a b : Fin (n+1)} {T : BinaryTree Nat} {w : Fin n→Nat}
    (P : Proper T w lo hi a b) (H : Sweep n hi) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (Z : Finset Nat) (K : Nat) :
    (K+1)*H.farCells (fineColor Z) ≤ (K+1)*(3*((Z.card+1)*K)+7*H.positives+H.farFees T w)+2*H.farVolume := by
  have cover (y : Nat) (_ : y∈(H.state 0).inorder) : fineColor Z y∈Finset.range (Z.card+1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  simpa using H.far_bill P cuts real (fineColor Z) (fine_monotone Z) _ cover K

theorem marked_far_bill {lo : Fin (n+1)→Nat} {a b : Fin (n+1)} {T : BinaryTree Nat} {w : Fin n→Nat}
    (P : Proper T w lo hi a b) (H : Sweep n hi) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (Z : Finset Nat) (K : Nat) :
    (K+1)*(∑i,(H.step i).markedFar Z) ≤ (K+1)*(3*((Z.card+1)*K)+7*H.positives+H.farFees T w)+2*H.farVolume :=
  (Nat.mul_le_mul_left _ (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (H.step i).markedFar_le (H.ordered _) Z))).trans
    (H.fine_far_bill P cuts real Z K)

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.charged_far_bill
#print axioms SplayLaminar.Packet.Sweep.marked_far_bill
