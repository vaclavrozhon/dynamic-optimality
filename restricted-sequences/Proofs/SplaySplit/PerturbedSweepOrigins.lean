import SplaySplit.PerturbedSweep
import SplayLaminar.PacketFirstRelease

/-! Targetwise historical provenance of an actual real lower holder
through complete, native near, far, and passive cut steps. -/
namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical.GapHolder
open SplayLaminar.Packet SplayLaminar.Packet.Retirement
noncomputable section

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

theorem past_real (r : SweepRow hi l l' t u) (f : Nat→Nat) {p y : Nat} (foreign : f p≠f y)
    (noReset : y∉r.resetsAt f)
    (noCapture : ∀m,r.ownMatch=some m→(y,some p)∉captured m)
    (after : (y,some p)∈holders none u) : (y,some p)∈holders none t := by
  cases r with
  | idle => exact after
  | far m =>
    apply no_reissue m _ foreign after
    simpa [resetsAt] using noReset
  | own x T m bst has lx xh sx shape tape =>
    have before:=no_prior_cross m (noCapture m rfl) after
    rw [shape] at before
    exact unselected_clip bst lx before
end SweepRow

namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)

theorem origin_before (f : Nat→Nat) {p y : Nat} (d : Fin (n+1)) (foreign : f p≠f y)
    (noReset : ∀i : Fin n,i.succ≤d→y∉(H.step i).resetsAt f)
    (noCapture : ∀i : Fin n,i.succ≤d → ∀m,(H.step i).ownMatch=some m→(y,some p)∉captured m)
    (atDate : (y,some p)∈holders none (H.state d)) :
    ∀j≤d,(y,some p)∈holders none (H.state j) :=
  edge_initial_before H.state d atDate (fun i before later=>
    (H.step i).past_real f foreign (noReset i before) (noCapture i before) later)

theorem native_origin (f : Nat→Nat) (S : Finset Nat) {p y : Nat} (outside : y∉S)
    (reset : ∀i,(H.step i).resetsAt f⊆S)
    (covers : ∀i m,(H.step i).ownMatch=some m→∀z a,(z,some a)∈captured m→f a≠f z→z∈S)
    (i : Fin n) {T : BinaryTree Nat} {x : Nat}
    (bst : T.IsBST) (ly : H.cut i.castSucc≤y) (yh : y≤hi)
    (lp : H.cut i.castSucc≤p) (px : p<x) (xh : x≤hi) (member : y∈T)
    (state : H.state i.castSucc=clip (H.cut i.castSucc) hi T) (foreign : f p≠f y)
    (edge : whereLower y none T=some p) : smaller y none (H.state 0)=some p := by
  have within:y∈(clip (H.cut i.castSucc) hi T).inorder:=by
    rw [clip_filter _ bst]
    exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 member,decide_eq_true ⟨ly,yh⟩⟩
  have owner:=clip_preserves_interior bst ly yh lp (px.le.trans xh) edge
  have actual : (y,some p)∈holders none (H.state i.castSucc):=by
    rw [state,←owner]
    exact stored (clip_order _ _ _ bst) none within
  have init := H.origin_before f i.castSucc foreign (fun j _ bad=>outside (reset j bad))
    (fun j _ m hm bad=>outside (covers j m hm y p bad foreign)) actual 0 (Fin.zero_le _)
  exact (holder_named H.init init).2.symm

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.Sweep.native_origin
