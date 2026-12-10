import SplaySplit.PerturbedExposure
import SplaySplit.PerturbedSweepInvoice

namespace SplaySplit.Perturbed.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayLaminar.Packet
noncomputable section

theorem smaller_lt (t:DequeSplay.Tree) {y:Nat} (p:Option Nat) (bound:∀a,p=some a→a<y) :
    ∀a,smaller y p t=some a→a<y := by
  induction t generalizing p with
  | nil=>exact bound
  | node x l r il ir=>
    by_cases same:y=x
    · simpa [smaller,same] using bound
    by_cases left:y<x
    · simpa [smaller,same,left] using il p bound
    · simpa [smaller,same,left] using ir (some x) (by intro a eq;have:=Option.some.inj eq;omega)

namespace Sweep
variable {n hi:Nat} (H:Sweep n hi)

theorem First.external {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f)
    {y:Nat} {i:Fin n} (first:H.First f y i) : y∈externalNames (H.state 0) f := by
  have before:=H.first_pre f first.hit first.fresh first.quiet (one.weak H mono) le_rfl
  have hot:=((H.step i).cross_survives_free (H.ordered _) f first.hit).2
  have release:=before.symm.trans hot
  have orig:=((H.inventory _ _).1 (first.live H le_rfl)).1
  refine mem_filter.2 ⟨List.mem_toFinset.2 orig,?_⟩
  cases own:smaller y none (H.state 0) with
  | none=>simp [origin,own,boundCode]
  | some a=>
    have aLT:=smaller_lt (H.state 0) none (by simp) a own
    have aLe:=mono aLT.le
    have diff:f a≠f y:=by
      intro eq
      simp [starts,current,own,tag,eq,Tag.drop] at release
    simp [origin,own,boundCode]
    omega

def quietCrosses (f:Nat→Nat) : Finset Nat := by
  classical
  exact (H.state 0).inorder.toFinset.filter (fun y=>(∃i,(H.step i).Cross f y) ∧ ∀i,y∉(H.step i).resetsAt f)

def selected (f:Nat→Nat) : Finset Nat :=
  (H.quietCrosses f ∪ univ.biUnion (fun i=>(H.step i).resetsAt f)) ∪
    univ.biUnion (fun i=>(H.step i).source.toFinset)

theorem cross_selected {f:Nat→Nat} {i:Fin n} {y:Nat} (hit:(H.step i).Cross f y) :
    y∈H.selected f := by
  classical
  by_cases quiet:∀s:Fin n,y∉(H.step s).resetsAt f
  · have actual:=((H.step i).cross_survives_free (H.ordered _) f hit).1
    exact mem_union_left _ (mem_union_left _ (mem_filter.2
      ⟨List.mem_toFinset.2 ((H.inventory _ _).1 actual).1,⟨i,hit⟩,quiet⟩))
  · push Not at quiet
    obtain ⟨s,yes⟩:=quiet
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨s,mem_univ _,yes⟩))

theorem quiet_has_first {f:Nat→Nat} {y:Nat} (ym:y∈H.quietCrosses f) :
    ∃t,H.First f y t := by
  classical
  obtain ⟨_,⟨i,hit⟩,quiet⟩:=mem_filter.1 ym
  let A:=univ.filter (fun i:Fin n=>(H.step i).Cross f y)
  have ne:A.Nonempty:=⟨i,mem_filter.2 ⟨mem_univ _,hit⟩⟩
  have seen : (H.step (A.min' ne)).Cross f y := (mem_filter.mp (show A.min' ne∈A from min'_mem _ _)).2
  refine ⟨A.min' ne,⟨seen,?_,quiet⟩⟩
  intro v small yes
  exact (not_lt_of_ge (min'_le A v (mem_filter.2 ⟨mem_univ _,yes⟩))) small

theorem quiet_bound {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f) (k:Nat) :
    2*k*(H.quietCrosses f).card ≤ (2*(palette (H.state 0) f).card+1)*k^2+
      4*∑i:Fin n,(H.step i).roots.card := by
  classical
  let Y:=H.quietCrosses f
  by_cases empty:Y=∅
  · change 2*k*Y.card≤_
    simp [empty]
  obtain ⟨w,wm⟩:=nonempty_iff_ne_empty.2 empty
  obtain ⟨i,_⟩:=H.quiet_has_first wm
  let date:=fun y=>if ym:y∈Y then Classical.choose (H.quiet_has_first ym) else i
  have first:∀y∈Y,H.First f y (date y):=by
    intro y ym
    simpa [date,ym] using Classical.choose_spec (H.quiet_has_first ym)
  let p:=origin (H.state 0) f
  let count:=fun a=> (Y.filter (fun y=>p y=a)).card
  have squares:=H.first_squares mono one Y date first
  change (∑a∈Y.image p,(count a)^2)≤_ at squares
  have bin:∀y∈Y,y∈externalNames (H.state 0) f:=fun y ym=>(first y ym).external H mono one
  have cover:Y.image p⊆externalPackets (H.state 0) f:=by
    intro a am
    obtain ⟨y,ym,rfl⟩:=mem_image.1 am
    obtain ⟨inside,dir⟩:=mem_filter.1 (bin y ym)
    exact mem_filter.2 ⟨mem_image.2 ⟨(y,smaller y none (H.state 0)),Multiset.mem_toFinset.2
      (stored H.init none (List.mem_toFinset.1 inside)),rfl⟩,dir⟩
  have blocks:=(card_le_card cover).trans (external_count _ H.init f mono)
  have point (a):2*k*count a≤k^2+(count a)^2:= by
    rcases le_total k (count a) with h|h
    · have:=Nat.mul_le_mul_left k h
      obtain ⟨d,ed⟩:=Nat.exists_eq_add_of_le h
      rw [ed]
      nlinarith
    · obtain ⟨d,ed⟩:=Nat.exists_eq_add_of_le h
      rw [ed]
      nlinarith
  have total:=sum_le_sum (s:=Y.image p) (fun a _=>point a)
  have bins:(∑a∈Y.image p,count a)=Y.card:=by
    change (∑a∈Y.image p,(Y.filter (fun y=>p y=a)).card)=_
    rw [sum_card_fiberwise_eq_card_filter]
    rw [filter_eq_self.2 (fun y ym=>mem_image_of_mem p ym)]
  rw [←mul_sum,bins,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at total
  exact total.trans (Nat.add_le_add (Nat.mul_le_mul_right _ blocks) squares)

theorem selection_bound {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f) (k:Nat) :
    2*k*(H.selected f).card ≤ (2*(palette (H.state 0) f).card+1)*k^2+
      4*∑i:Fin n,(H.step i).roots.card+
      2*k*(∑i:Fin n,(((H.step i).resetsAt f).card+(H.step i).paidOwn)) := by
  have resets:=Finset.card_biUnion_le (s:=univ) (t:=fun i:Fin n=>(H.step i).resetsAt f)
  have src:=Finset.card_biUnion_le (s:=univ) (t:=fun i:Fin n=>(H.step i).source.toFinset)
  have row {hi l l' t u} (r:SweepRow hi l l' t u) : r.source.toFinset.card≤r.paidOwn:=by
    cases r <;> simp [SweepRow.source,SweepRow.ownMatch,SweepRow.paidOwn]
  have each (i:Fin n):=(row (H.step i))
  have pivots:=src.trans (sum_le_sum fun i _=>each i)
  have size: (H.selected f).card≤(H.quietCrosses f).card+
      ((∑i:Fin n,((H.step i).resetsAt f).card)+(∑i:Fin n,(H.step i).paidOwn)):=by
    unfold selected
    have a:=card_union_le (H.quietCrosses f) (univ.biUnion (fun i=>(H.step i).resetsAt f))
    have b:=card_union_le (H.quietCrosses f∪univ.biUnion (fun i=>(H.step i).resetsAt f))
      (univ.biUnion (fun i=>(H.step i).source.toFinset))
    omega
  have sum:=Nat.mul_le_mul_left (2*k) size
  rw [Nat.mul_add,←sum_add_distrib] at sum
  exact sum.trans (Nat.add_le_add_right (H.quiet_bound mono one k) _)

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.Sweep.selection_bound
