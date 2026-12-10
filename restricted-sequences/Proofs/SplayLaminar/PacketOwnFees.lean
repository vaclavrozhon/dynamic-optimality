import SplayLaminar.PacketWordVolume
import SplayLaminar.PacketMarkedFar

/-! The selected own-row singlets and all far charges debit the same
localized physical receiver calendar, with disjoint own and far dates. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}

theorem exterior_on (r:SweepRow hi l l' t u) (S:Finset Nat) : r.lowExterior S⊆r.contactsAt := by
  cases r with
  | idle=>exact Finset.empty_subset _
  | far=>exact Finset.empty_subset _
  | own lo T m bst has _ _ src shape tape=>
    intro y ym
    obtain ⟨sel,_⟩:=Finset.mem_filter.1 ym
    obtain ⟨_,hit⟩:=Finset.mem_filter.1 sel
    apply List.mem_toFinset.2
    have names:(ownTape m).unzip.1=(ownTape m).map Prod.fst:=by simp
    rw [names]
    exact List.mem_map.2 ⟨(y,Role.single),hit,rfl⟩

theorem original_source {r:SweepRow hi l l' t u} {T : BinaryTree Nat} {x y : Nat} {active : Prop}
    (h : r.Original T x active) (yes : r.source=some y) :
    x=y ∧ active ∧ l≤x ∧ x≤hi := by
  rw [h.source] at yes
  split at yes
  next cond=>exact ⟨Option.some.inj yes,cond⟩
  next=>contradiction

end SweepRow

namespace Sweep
variable {n hi : Nat}

def nearFees (H:Sweep n hi) (T:BinaryTree Nat) (w:Fin n→Nat) :=
  ∑i,((H.step i).contactsAt∩Gap.receiverSet T w i).card

theorem own_exterior_fees {lo : Fin (n+1)→Nat} {a b : Fin (n+1)} {T : BinaryTree Nat} {w : Fin n→Nat}
    (P : Proper T w lo hi a b) (H : Sweep n hi) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (active : ∀i∈during a b,lo i.castSucc≤w i → w i≤hi → ∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    {γ : Type*} [DecidableEq γ] (S : Finset Nat) (label : Nat→γ) :
    (∑i,(((H.step i).lowExterior S).image label).card) ≤ (S.image label).card+H.nearFees T w := by
  have old:=H.low_exterior_sites label S T w (fun i _ h=>(SweepRow.original_source (real i) h).1)
    (fun i y q h=>(real i).pair y q h) (by
      intro i y ym
      obtain ⟨_,x,sx,_⟩:=(H.step i).exterior_mate S ym
      obtain ⟨rfl,im,lx,xh⟩:=SweepRow.original_source (real i) sx
      have floor:H.cut i.castSucc=lo i.castSucc:=(cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
      rw [floor] at lx
      apply active i im lx xh y
      have on: y∈(H.step i).contactsAt := (H.step i).exterior_on S ym
      cases q : (H.step i).ownMatch with
      | none=>simp [SweepRow.source,q] at sx
      | some m=>
        rw [SweepRow.original_contacts (real i) q (seq_bst P.bst w _) (seq_member (P.has i) w _)] at on
        obtain ⟨raw,range⟩:=List.mem_filter.1 (List.mem_toFinset.1 on)
        simp [inRange] at range
        exact List.mem_filter.2 ⟨raw,by simp [inRange];omega⟩)
  apply old.trans (Nat.add_le_add_left _ _)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro y ym
  obtain ⟨seen,recv⟩:=Finset.mem_inter.1 ym
  exact Finset.mem_inter.2 ⟨(H.step i).exterior_on S seen,recv⟩

theorem native_selected_fees {lo : Fin (n+1)→Nat} {a b : Fin (n+1)} {T : BinaryTree Nat} {w : Fin n→Nat}
    (P : Proper T w lo hi a b) (H : Sweep n hi) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (active : ∀i∈during a b,lo i.castSucc≤w i → w i≤hi → ∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f : Nat→Nat) (S : Finset Nat)
    (separate : ∀i x,(H.step i).source=some x→∀p∈(H.state 0).inorder,∀y∈(H.state 0).inorder,p<x→x<y→f p≠f y)
    (picked : ∀i m,(H.step i).ownMatch=some m→∀y p,(y,some p)∈captured m→f p≠f y→p∈S) :
    (∑i,((H.step i).selectedSingles S).card) ≤
      3*(∑i,(H.step i).paidOwn)+H.nearFees T w+4*S.card+(∑i,(H.step i).chargedFar f) := by
  have inv:=H.selected_singletons f S separate picked
  have fee:=H.own_exterior_fees P cuts real active S id
  simp only [Finset.image_id] at fee
  omega
end Sweep

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.native_selected_fees
