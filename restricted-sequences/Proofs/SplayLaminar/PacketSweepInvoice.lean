import SplayLaminar.PacketSweep
import SplayLaminar.PacketRetirementRun

/-! Price all selected singleton contacts on own rows of a complete
physical arm. No hypothesis is imposed on unoccupied ranks. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical.Gap.Block (band band_sum)
open Retirement
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}

def selectedSingles (S : Finset Nat) : SweepRow hi l l' t u → Finset Nat
  | .own _ _ _ m ..=>S.filter (fun y=>(y,Role.single)∈ownTape m)
  | _=>∅

def lowExterior (S : Finset Nat) : SweepRow hi l l' t u → Finset Nat
  | .own _ x T m ..=>(S.filter (fun y=>(y,Role.single)∈ownTape m)).filter
      (fun y=>∃q,q<l ∧ q<x ∧ Mates (descend T x).2 y q)
  | _=>∅

def paidOwn : SweepRow hi l l' t u → Nat
  | .own ..=>1
  | _=>0

def chargedFar (f : Nat→Nat) : SweepRow hi l l' t u → Nat
  | .far _ m=>resets f none m
  | _=>0

theorem selected_invoice (r : SweepRow hi l l' t u) (f : Nat→Nat) (S : Finset Nat)
    (separate : ∀x,r.source=some x→∀p∈t.inorder,∀y∈t.inorder,p<x→x<y→f p≠f y)
    (picked : ∀m,r.ownMatch=some m→∀y p,(y,some p)∈captured m→f p≠f y→p∈S) :
    (r.selectedSingles S).card+mass f S (holders none u) ≤
    3*r.paidOwn+(r.lowExterior S).card+2*(band S l l').card+r.chargedFar f+mass f S (holders none t) := by
  cases r with
  | idle =>simp [selectedSingles,lowExterior,paidOwn,chargedFar]
  | far m =>
    have price:=Retirement.far f S m
    simp only [selectedSingles,lowExterior,paidOwn,chargedFar,Finset.card_empty,Nat.zero_add,Nat.mul_zero]
    omega
  | own x T m bst has lx xh source before tape =>
    let E:=S.filter (fun y=>(y,Role.single)∈ownTape m)
    have clipMem (y : Nat) (ym:y∈T) (low:l≤y) (high:y≤hi) : y∈(clip l hi T).inorder := by
      rw [clip_filter _ bst]
      exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 ym,decide_eq_true ⟨low,high⟩⟩
    have price:=own_single_budget_on bst has lx f S E tape (fun _ h=>mem_filter.1 h) (by
      intro p pm y ym lp px xy yh
      have id : (SweepRow.own l x T m bst has lx xh source before tape).source=some x := by
        simp [SweepRow.source,ownMatch,source]
      exact separate x id p (clipMem _ pm lp (px.le.trans xh)) y (clipMem _ ym (lx.trans xy.le) yh) px xy)
    have hold:=Retirement.near f S m (picked m rfl)
    rw [before] at hold
    have cap:(S.filter (fun p=>l≤p ∧ p<x)).card≤(band S l (x+1)).card:=by
      apply card_le_card
      intro z zm
      obtain ⟨sel,low,high⟩:=mem_filter.1 zm
      exact mem_filter.2 ⟨sel,low,by omega⟩
    change E.card+_≤3*1+(E.filter _).card+2*(band S l (x+1)).card+0+_
    omega
end SweepRow

namespace Sweep
variable {n hi : Nat}

theorem selected_singletons (H : Sweep n hi) (f : Nat→Nat) (S : Finset Nat)
    (separate : ∀i x,(H.step i).source=some x→∀p∈(H.state 0).inorder,
       ∀y∈(H.state 0).inorder,p<x→x<y→f p≠f y)
    (picked : ∀i m,(H.step i).ownMatch=some m→∀y p,(y,some p)∈captured m→f p≠f y→p∈S) :
    (∑i,((H.step i).selectedSingles S).card) ≤
      3*(∑i,(H.step i).paidOwn)+(∑i,((H.step i).lowExterior S).card)+
      3*S.card+(∑i,(H.step i).chargedFar f) := by
  let M:=fun i=>mass f S (holders none (H.state i))
  let B:=fun i : Fin n=>(band S (H.cut i.castSucc) (H.cut i.succ)).card
  have one (i : Fin n) :=(H.step i).selected_invoice f S (by
    intro x source p pm y ym px xy
    exact separate i x source p ((H.inventory _ _).1 pm).1 y ((H.inventory _ _).1 ym).1 px xy) (picked i)
  have all:=Finset.sum_le_sum (s:=univ) (fun i _=>one i)
  simp only [Finset.sum_add_distrib] at all
  rw [←Finset.mul_sum,←Finset.mul_sum] at all
  have tel:=(Fin.sum_univ_castSucc M).symm.trans (Fin.sum_univ_succ M)
  have totalB:(∑i,B i)≤S.card:=band_sum S H.cut H.floor_mono
  have initial:M 0≤S.card:=Retirement.start f S _ H.init
  change (∑i,((H.step i).selectedSingles S).card)+(∑i : Fin n,M i.succ)≤
    3*(∑i,(H.step i).paidOwn)+(∑i,((H.step i).lowExterior S).card)+2*(∑i,B i)+
    (∑i,(H.step i).chargedFar f)+(∑i : Fin n,M i.castSucc) at all
  omega

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.selected_singletons
