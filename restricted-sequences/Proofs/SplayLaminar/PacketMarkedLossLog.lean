import SplayLaminar.PacketLossLog
import SplayLaminar.PacketSweepProject

namespace SplayLaminar.Packet.Sweep
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical SplayLaminar.Arm.Capped Finset
noncomputable section

variable {n hi : Nat} (H : Sweep n hi)
theorem selector_marked (S:Finset Nat) (cap:Nat) {y}
    (mem:y∈(H.state 0).inorder) (sel:y∈S) : y∈H.marked S cap := by
  obtain ⟨before,after,eq⟩:=List.append_of_mem mem
  cases after with
  | nil => exact (H.marked_cover S cap before y cap [] (by simp [eq]) sel).1
  | cons z zs => exact (H.marked_cover S cap before y z (zs++[cap]) (by simp [eq]) sel).1

theorem marked_loss_log {lo : Fin (n+1)→Nat} {a b:Fin (n+1)} {T : BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b) (cuts:∀i,H.cut i=lo (phaseDate a b i))
    (real:∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (active:∀i∈during a b,lo i.castSucc≤w i → w i≤hi → ∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f) (one:H.Singles f) (cap K:Nat) :
    let Z:=H.marked (H.selected f) cap
    (K+1)*(H.lossRows f Z).card ≤
      (K+1)*((2*(palette (H.state 0) f).card+Z.card+2)*(5+3*(K.log2+1))+
        3*∑i,(H.step i).paidOwn+H.nearFees T w)+∑i,(H.step i).roots.card :=
  H.loss_log P cuts real active f mono one _ (fun _ mem sel=>H.selector_marked _ cap mem sel) K

end
end SplayLaminar.Packet.Sweep
#print axioms SplayLaminar.Packet.Sweep.marked_loss_log
