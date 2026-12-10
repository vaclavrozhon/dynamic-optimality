import SplaySplit.PerturbedLossCensus
import SplayLaminar.PacketOwnFees

/-! Count a packet at most once per row, including when many keys in that
packet are physically unpaired during a single passive release. -/
namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

def datedSet {n:Nat} {γ:Type*} [DecidableEq γ] (rows:Fin n→Finset γ) : Finset (Fin n×γ) :=
  Finset.univ.biUnion (fun i=>(rows i).image (Prod.mk i))

theorem dated_mem {n:Nat} {γ:Type*} [DecidableEq γ] (rows:Fin n→Finset γ) (e : Fin n×γ) :
    e∈datedSet rows ↔ e.2∈rows e.1 := by
  constructor
  · intro hm
    obtain ⟨i,_,p⟩:=Finset.mem_biUnion.1 hm
    obtain ⟨v,vm,rfl⟩:=Finset.mem_image.1 p
    exact vm
  · intro rm
    exact Finset.mem_biUnion.2 ⟨e.1,Finset.mem_univ _,Finset.mem_image.2 ⟨e.2,rm,rfl⟩⟩

theorem dated_card {n:Nat} {γ:Type*} [DecidableEq γ] (rows:Fin n→Finset γ) :
    (datedSet rows).card=∑i,(rows i).card := by
  unfold datedSet
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun i _=>Finset.card_image_of_injective _ (fun x y h=>congrArg Prod.snd h))
  · intro i _ j _ neq
    refine Finset.disjoint_left.2 ?_
    intro z zi zj
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.1 zi
    obtain ⟨v,_,e⟩:=Finset.mem_image.1 zj
    exact neq (congrArg Prod.fst e.symm)

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}
def tips (r:SweepRow hi l l' t u) : Finset Nat := match r with
  | .own _ x T .. => endpointSet (hitsIn (x+1) hi T x)
  | _ => ∅

theorem tips_bound (r:SweepRow hi l l' t u) : r.tips.card≤2*r.paidOwn := by
  cases r with
  | idle | far => simp [tips,paidOwn]
  | own x T m bst has _ _ src shape tape =>
    have h:=endpoints_le (hitsIn (x+1) hi T x)
    change (endpointSet (hitsIn (x+1) hi T x)).card≤2*1
    split at h <;> omega

/-- Every extra case is owned by an actual extra-single key in the native
plan; all other cases use the literal physical adjacent-frame geometry. -/
theorem singleton_class (r:SweepRow hi l l' t u) (Y:Finset Nat) {y:Nat} (ym:y∈r.selectedSingles Y) :
    y∈r.tips ∨ y∈r.lowExterior Y ∨ r.retiringSingle y ∨ y∈r.extraNames := by
  cases r with
  | idle | far=>contradiction
  | own x T m bst has _ _ src shape native=>
    obtain ⟨inY,hit⟩:=Finset.mem_filter.1 ym
    obtain ⟨visit,extra|out|low|ret⟩:=
      native.plan.own_single_partition (lo:=l) native.path bst has (native.tape ▸ hit)
    · exact .inr (.inr (.inr (mem_inter.2
        ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨(y,Role.single),hit,rfl⟩),List.mem_toFinset.2 extra⟩)))
    · exact .inl (Finset.mem_filter.2 ⟨List.mem_toFinset.2 visit,out⟩)
    · exact .inr (.inl (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨inY,hit⟩,low⟩))
    · exact .inr (.inr (.inl ⟨hit,ret⟩))

theorem single_mem (r:SweepRow hi l l' t u) {Y:Finset Nat} {y:Nat} (ym:y∈r.selectedSingles Y) : y∈Y := by
  cases r with
  | idle | far=>contradiction
  | own=> exact (Finset.mem_filter.1 ym).1

private theorem single_near_names (m:NearMatch) {y:Nat} (hit:(y,Role.single)∈ownTape m) : y∈nearKeys m := by
  induction m with
  | source=>simp [ownTape] at hit
  | single a A m ih=>
    simp only [ownTape,List.mem_cons] at hit
    rcases hit with eq|sub
    · exact List.mem_cons.mpr (.inl (congrArg Prod.fst eq))
    · exact List.mem_cons.mpr (.inr (ih (by assumption)))
  | pair b B a A m ih=>
    simp only [ownTape,List.mem_cons,Prod.mk.injEq,reduceCtorEq,and_false,false_or] at hit
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih (by assumption)))

theorem single_root (r:SweepRow hi l l' t u) {Y:Finset Nat} {y:Nat} (ym:y∈r.selectedSingles Y) : y∈r.roots := by
  cases r with
  | idle | far=>contradiction
  | own x T m bst has _ _ src shape tape=>
    have hit:(y,Role.single)∈ownTape m:=(Finset.mem_filter.1 ym).2
    change y∈(nearKeys m).toFinset
    apply List.mem_toFinset.2
    exact single_near_names m hit
theorem cross_target (r:SweepRow hi l l' t u) (f:Nat→Nat) {p y} {m:NearMatch}
    (given:r.ownMatch=some m) (cap:(y,some p)∈captured m) (diff:f p≠f y) : r.Cross f y := by
  cases r with
  | idle | far=>contradiction
  | own x T m' bst has lx hx src shape tape=>
    have eq:m'=m:=Option.some.inj given
    subst m'
    exact ⟨p,y,(pair_edges m _ _).2 cap,diff,.inr rfl⟩

theorem single_restrict (r:SweepRow hi l l' t u) {A Y:Finset Nat} {y:Nat}
    (h:y∈r.selectedSingles A) (ym:y∈Y) : y∈r.selectedSingles Y := by
  cases r with
  | idle | far=>contradiction
  | own=>exact Finset.mem_filter.2 ⟨ym,(Finset.mem_filter.1 h).2⟩
end SweepRow
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.SweepRow.singleton_class
