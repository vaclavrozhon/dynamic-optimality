import SplayLaminar.PacketRetirementSingles
import SplayTraversal.GapBlockStock

namespace SplayLaminar.Packet.Retirement
open DequeSplay DequeSplay.RightCompiler DequeSplay.StaticPath DequeSplay.Relaxed
open SplayTree BinaryTree SplayTraversal.Fringe SplayTraversal.Physical
open SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Inputs for one physical, endpoint-clipped minimum-arm step. The two
budgets count own rows and real external-holder far resets. The unmatched
names in E are original physical frames, before endpoint clipping. -/
inductive EdgeStep (f : Nat→Nat) (S : Finset Nat) :
    Nat→Nat→Tree→Tree→Finset Nat→Nat→Nat→Prop
  | idle (lo : Nat) (t : Tree) : EdgeStep f S lo lo t t ∅ 0 0
  | far (lo : Nat) (m : Matching) :
    EdgeStep f S lo lo m.before m.after ∅ 0 (resets f none m)
  | own {x lo hi : Nat} {T : BinaryTree Nat} {E : Finset Nat} (m : NearMatch)
    (bst : T.IsBST) (has : x∈T) (lx : lo≤x) (start : m.before=clip x hi T)
    (separate : ∀p y,lo≤p → p<x → x<y → y≤hi → f p≠f y)
    (selected : ∀y p,(y,some p)∈captured m → f p≠f y → p∈S)
    (charge : ∀y∈E,y∈S ∧ x<y ∧ y≤hi ∧ ∃a,lo≤a ∧ a<x ∧ Mates (descend T x).2 y a) :
    EdgeStep f S lo (x+1) (clip lo hi T) m.after E 1 0

theorem EdgeStep.floor_mono {f S lo hi t u E q r} (step : EdgeStep f S lo hi t u E q r) : lo≤hi := by
  cases step <;> omega

theorem EdgeStep.invoice {f S lo hi t u E q r} (step : EdgeStep f S lo hi t u E q r) :
    E.card+mass f S (holders none u) ≤ q+2*(Gap.Block.band S lo hi).card+r+mass f S (holders none t) := by
  cases step with
  | idle =>simp
  | far lo m=>
    have debt:=SplayLaminar.Packet.Retirement.far f S m
    simp only [Finset.card_empty,Nat.zero_add]
    omega
  | @own x lo hi T E m bst has lx source sep choose charge=>
    have all:=physical_cut_singles bst has f S E lo hi lx sep charge
    have toEnd:=near f S m choose
    rw [source] at toEnd
    have size:(S.filter (fun p=>lo≤p ∧ p<x)).card≤(Gap.Block.band S lo (x+1)).card:=by
      apply card_le_card
      intro z zm;obtain ⟨inS,lower,upper⟩:=mem_filter.1 zm
      exact mem_filter.2 ⟨inS,lower,by omega⟩
    omega

theorem total {n : Nat} (f : Nat→Nat) (S : Finset Nat)
    (cut : Fin (n+1)→Nat) (ts : Fin (n+1)→Tree) (E : Fin n→Finset Nat) (Q R : Fin n→Nat)
    (init : (ts 0).Ordered)
    (steps : ∀i,EdgeStep f S (cut i.castSucc) (cut i.succ) (ts i.castSucc) (ts i.succ) (E i) (Q i) (R i)) :
    (∑i,(E i).card)+mass f S (holders none (ts (Fin.last n))) ≤
      (∑i,Q i)+3*S.card+(∑i,R i) := by
  let H:=fun t=>mass f S (holders none (ts t))
  let B:=fun i : Fin n=>(Gap.Block.band S (cut i.castSucc) (cut i.succ)).card
  have one (i : Fin n) : (E i).card+H i.succ≤ Q i+2*B i+R i+H i.castSucc:=(steps i).invoice
  have whole:=Finset.sum_le_sum (s:=univ) (fun i _=>one i)
  simp only [Finset.sum_add_distrib] at whole
  rw [←Finset.mul_sum] at whole
  have tel:=(Fin.sum_univ_castSucc H).symm.trans (Fin.sum_univ_succ H)
  have growth:Monotone cut:=Fin.monotone_iff_le_succ.2 (fun i=>(steps i).floor_mono)
  have totalB:(∑i,B i)≤S.card:=Gap.Block.band_sum S cut growth
  have initial:H 0≤S.card:=start f S _ init
  change _+H (Fin.last n)≤_
  omega

end
end SplayLaminar.Packet.Retirement
#print axioms SplayLaminar.Packet.Retirement.total
