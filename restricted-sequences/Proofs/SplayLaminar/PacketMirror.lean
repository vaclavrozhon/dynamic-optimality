import SplayLaminar.PacketMarkedFar
import SplayLaminar.PhysicalMaxArm

/-! Reflected proper sweeps preserve the exact original physical receivers.
The reflection is pointwise and does not impose reflected preorder avoidance. -/
namespace SplayLaminar.Packet.Mirror
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical SplayTraversal.Physical.Gap
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n N : Nat}

theorem component {w : Fin n→Nat} (bounded : ∀i,w i≤N) (i : Fin n) {y : Nat} (yn : y≤N) :
    InComponent (fun j=>N-w j) i (N-y) ↔ InComponent w i y := by
  dsimp only [InComponent]
  have wi:=bounded i
  constructor
  · intro ⟨a,b⟩
    constructor
    · intro u ui low
      have wu:=bounded u
      have t:=b u ui (by omega)
      omega
    · intro u ui high
      have wu:=bounded u
      have t:=a u ui (by omega)
      omega
  · intro ⟨a,b⟩
    constructor
    · intro u ui high
      have wu:=bounded u
      have t:=b u ui (by omega)
      omega
    · intro u ui low
      have wu:=bounded u
      have t:=a u ui (by omega)
      omega

theorem crossings {w : Fin n→Nat} (bounded : ∀i,w i≤N) (i : Fin n) (fs : List (Frame Nat))
    (bound : ∀f∈fs,f.key≤N) :
    crossingNames (fun y=>decide (InComponent (fun k=>N-w k) i y)) (fs.map (invFrame N)) =
      (crossingNames (fun y=>decide (InComponent w i y)) fs).map (N-·) := by
  induction fs using List.twoStepInduction with
  | nil=>rfl
  | singleton f=>rfl
  | cons_cons f g fs ih=>
    have t:=ih (fun p pm=>bound p (by simp [pm]))
    have fcode:=component bounded i (bound f (by simp))
    have gcode:=component bounded i (bound g (by simp))
    simp only [List.map_cons,crossingNames,invFrame,fcode,gcode]
    by_cases left:InComponent w i f.key <;> by_cases right:InComponent w i g.key <;> simp [left,right,t]

theorem state_bound {T:BinaryTree Nat} (bound:∀y∈T,y≤N) (w : Fin n→Nat) (i : Fin (n+1)) :
    ∀y∈splaySeq T w i,y≤N := by
  intro y ym
  have mem:=mem_iff_mem_toKeyList.1 ym
  rw [seq_keys] at mem
  exact bound y (mem_iff_mem_toKeyList.2 mem)

theorem reflected_word {T:BinaryTree Nat} {w : Fin n→Nat} (bound:∀y∈T,y≤N) (has:∀i,w i∈T)
    (j : Fin (n+1)) :
    splaySeq (invT N T) (fun i=>N-w i) j=invT N (splaySeq T w j) := by
  induction j using Fin.induction with
  | zero=>rfl
  | succ i ih=>
    rw [splaySeq_succ,splaySeq_succ,ih]
    exact inv_splay (bound _ (has i)) (state_bound bound w i.castSucc)

theorem receivers {T : BinaryTree Nat} {w : Fin n→Nat} (bst:T.IsBST)
    (has:∀i,w i∈T) (bound:∀y∈T,y≤N) (i : Fin n) :
    receiverSet (invT N T) (fun j=>N-w j) i=(receiverSet T w i).image (N-·) := by
  have window:=state_bound bound w i.castSucc
  have facts:=search_facts (w i) (splaySeq T w i.castSucc) (seq_bst bst w _)
  unfold receiverSet
  rw [reflected_word bound has,inv_descend (bound _ (has i)) window]
  rw [crossings (fun k=>bound _ (has k)) i _ (fun f fm=>window _ (facts.keys _ fm))]
  ext y
  simp

end
end SplayLaminar.Packet.Mirror
#print axioms SplayLaminar.Packet.Mirror.receivers
