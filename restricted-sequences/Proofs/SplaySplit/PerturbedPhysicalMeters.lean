import SplaySplit.PerturbedBills
import SplaySplit.PerturbedWordColors
import SplayLaminar.PacketEstimate

namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical SplayLaminar.Arm.Capped Finset
open SplayLaminar.Packet.Retirement
open SplayLaminar.Packet
noncomputable section
namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

theorem reset_list_price (r:SweepRow hi l l' t u) (f:Nat→Nat):
    (r.resetsAt f).card≤r.chargedFar f := by
  cases r with
  | idle | own=>simp [resetsAt,chargedFar]
  | far m=>exact (List.toFinset_card_le _).trans_eq (Retirement.resetList_length f m none)

theorem root_volume (r:SweepRow hi l l' t u) : r.roots.card≤r.paidOwn+r.contactsAt.card := by
  cases r with
  | idle | far=>simp [roots,paidOwn,contactsAt]
  | own x T m bst has lx xh src shape tape=>
    change (ends m).card≤1+(ownTape m).unzip.1.toFinset.card
    rw [roots_tape,Nat.add_comm 1]
    exact card_insert_le _ _

theorem cross_left (r:SweepRow hi l l' t u) (f:Nat→Nat) {m:NearMatch} {y p:Nat}
    (actual:r.ownMatch=some m) (paid:(y,some p)∈captured m) (diff:f p≠f y) : r.Cross f p := by
  cases r with
  | idle | far=>simp [ownMatch] at actual
  | own x T M bst has lx xh src shape tape=>
    obtain rfl: M=m:=Option.some.inj actual
    exact ⟨p,y,(pair_edges _ _ _).2 paid,diff,.inl rfl⟩

end SweepRow

def physicalConstant :=
  (200*(Sweep.sparseConstant+1))*(200*(Sweep.sparseConstant+1)+1)^2

end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.SweepRow.root_volume
#print axioms SplaySplit.Perturbed.Packet.SweepRow.cross_left
