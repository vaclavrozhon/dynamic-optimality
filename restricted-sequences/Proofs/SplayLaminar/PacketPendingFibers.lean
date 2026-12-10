import SplayLaminar.PacketPendingDates
import SplayLaminar.PacketPendingSingles

namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {u v : Tree}
theorem unmatched_in {r:SweepRow hi l l' u v} {y:Nat} {S:Finset Nat}
    (hit:y∈r.unmatched) (mem:y∈S) : y∈r.selectedSingles S := by
  cases r with
  | idle | far => simp [unmatched] at hit
  | own x T m bst has lo hi src shape tape => exact mem_filter.2 ⟨mem,(mem_singleNames m).1 hit⟩
end SweepRow

namespace Sweep
variable {n hi : Nat} (H : Sweep n hi) {f : Nat→Nat}

/-- Ground only the static cuts at source and reset names, and genuine
first cross dates for the remaining candidates. -/
structure Protected (Z Y : Finset Nat) (date : Nat→Fin n) (f : Nat→Nat) : Prop where
  clear : ∀y∈Y,y∉Z
  first : ∀y∈Y,H.First f y (date y)
  reset : ∀i,(H.step i).resetsAt f⊆Z
  source : ∀i y,(H.step i).source=some y → y∈Z

def entrants (f : Nat→Nat) (Z : Finset Nat) (i : Fin n) : Finset Nat :=
  (externalNames (H.state 0) f).filter (fun y=>y∉Z ∧ ∀j < i,¬(H.step j).Cross f y)

namespace Protected
variable {H} {Z Y:Finset Nat} {date:Nat→Fin n} (protected_:H.Protected Z Y date f)

private def group (p : Pkt) : Finset Nat := Y.filter (fun y=>H.fineOrigin f Z y=p)
private abbrev G (H:Sweep n hi) (f:Nat→Nat) (Z Y:Finset Nat) (p:Pkt) := @group n hi H f Z Y p

private theorem member {p} {y} (mem:y∈G H f Z Y p) :
    y∈Y ∧ H.fineOrigin f Z y=p := mem_filter.1 mem

private theorem origin {p} {x y} (mx:x∈G H f Z Y p) (my:y∈G H f Z Y p) :
    Packet.origin (H.state 0) f x=Packet.origin (H.state 0) f y :=
  congrArg Prod.fst ((member mx).2.trans (member my).2.symm)

include protected_

private theorem clear_between {p} {a b} (am:a∈G H f Z Y p) (bm:b∈G H f Z Y p)
    {y} (ay:a≤y) (yb:y≤b) : y∉Z := by
  intro bad
  rcases ay.eq_or_lt with eq|less
  · exact protected_.clear _ (member am).1 (eq ▸ bad)
  have diff := GapProjection.fine_increase less yb bad
  have same := congrArg Prod.snd ((member am).2.trans (member bm).2.symm)
  exact (ne_of_lt diff) same

private theorem native_bound (mono : Monotone f) (one : H.Singles f) (p : Pkt) (K : Nat) :
    (K+1)*((G H f Z Y p).image date).card ≤ (K+1)*(3+3*(K.log2+1)+
    ∑i,H.billException (G H f Z Y p) date i)+∑i,(H.billGround (G H f Z Y p) date i).card :=
  H.bill_dates_bound mono one (fun _ mem=>protected_.first _ (member mem).1) (fun _ ma _ mb=>origin ma mb)
    (fun _ am _ bm _ ay yb i m=>protected_.clear_between am bm ay yb (protected_.reset i m))
    (fun _ am _ bm _ ay yb i s=>protected_.clear_between am bm ay yb (protected_.source i _ s)) K

private theorem classified (mono:Monotone f) (one:H.Singles f) {p : Pkt} {i : Fin n} {y : Nat}
    (B : Bill (G H f Z Y p) date i) (m:y∈B.ground H) :
    y∈H.entrants f Z i ∧ H.fineOrigin f Z y=p := by
  obtain ⟨hit,l,u⟩ := mem_filter.1 m
  have low:=(member B.lmem)
  have high:=(member B.umem)
  have loc := origin B.lmem B.umem
  have outside := protected_.clear_between B.lmem B.umem l u
  have quiet (j) : y∉(H.step j).resetsAt f := fun m=>outside (protected_.reset j m)
  have src : (H.step i).source≠some y := fun m=>outside (protected_.source i y m)
  have fresh : ∀j < i,¬(H.step j).Cross f y := fun j ji=>
    H.span_no_cross mono one (protected_.first _ low.1) (protected_.first _ high.1) loc
      l u (ji.trans_le B.ldate) (ji.trans_le B.udate) quiet
  have ext := H.quiet_active_external mono one hit src fresh quiet
  have mid := origin_convex H.init mono (Finset.Subset.refl _)
    _ ((protected_.first _ low.1).external H mono one) y ext
    _ ((protected_.first _ high.1).external H mono one) l u loc
  have fine := GapProjection.fine_monotone Z
  have lowFine := fine l
  have hiFine := fine u
  have ends := congrArg Prod.snd (low.2.trans high.2.symm)
  change GapProjection.fineColor Z B.lower=GapProjection.fineColor Z B.upper at ends
  refine ⟨mem_filter.2 ⟨ext,outside,fresh⟩,?_⟩
  rw [←low.2]
  exact Prod.ext mid (by change GapProjection.fineColor Z y=GapProjection.fineColor Z B.lower;omega)

private theorem ground_fiber (mono:Monotone f) (one:H.Singles f) (p:Pkt) (i:Fin n) :
    H.billGround (G H f Z Y p) date i ⊆ (H.step i).roots.filter (fun y=>H.fineOrigin f Z y=p) := by
  unfold billGround
  split
  next marked =>
    intro y mem
    exact mem_filter.2 ⟨(mem_filter.1 mem).1,(protected_.classified mono one (billAt _ _ marked) mem).2⟩
  next => exact empty_subset _

private theorem exception_fiber (mono:Monotone f) (one:H.Singles f) (p:Pkt) (i:Fin n) :
    H.billException (G H f Z Y p) date i ≤
    if p∈((H.step i).selectedSingles (H.entrants f Z i)).image (H.fineOrigin f Z) then 1 else 0 := by
  unfold billException
  split
  next marked =>
    let B := billAt _ _ marked
    by_cases clean:B.clean H
    · simp [clean,B] at *
    · have fail:=clean
      change ¬∀y∈(H.step i).unmatched,B.lower≤y → y≤B.upper → False at fail
      push Not at fail
      obtain ⟨y,single,low,high⟩:=fail
      have root: y ∈ (H.step i).roots := (H.step i).single_root (SweepRow.unmatched_in single (mem_singleton_self y))
      have data:=protected_.classified mono one B (mem_filter.2 ⟨root,low,high.1⟩)
      have included:=mem_image.2 ⟨y,SweepRow.unmatched_in single data.1,data.2⟩
      change (if B.clean H then 0 else 1)≤_
      simp [clean,included]
  next => exact Nat.zero_le _

private theorem days (mono:Monotone f) (p : Pkt) :
    (G H f Z Y p).card ≤ 2*((G H f Z Y p).image date).card := by
  let D:=G H f Z Y p
  have width (i:Fin n): (D.filter (fun y=>date y=i)).card≤2 := by
    let E:=D.filter (fun y=>date y=i)
    have ready (y) (ym:y∈E) : ∃z,Neighbors (H.step i).roots y z ∧ f y≠f z := by
      obtain ⟨gp,dt⟩:=mem_filter.1 ym
      have prior:=protected_.first y (member gp).1
      have physical : H.First f y i := Eq.mp (congrArg (H.First f y) dt) prior
      exact (H.step i).cross_neighbor (H.ordered _) f physical.hit
    have fee:=crossing_at_an_end (H.step i).roots E f mono (fun y ym=>(ready y ym).choose_spec.1.1)
      (fun _ ma _ mb=>Nat.succ.inj (congrArg Prod.snd (origin (mem_filter.1 ma).1 (mem_filter.1 mb).1)))
    rwa [filter_eq_self.2 ready] at fee
  have count : (∑i∈D.image date,(D.filter (fun y=>date y=i)).card)=D.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.2 (fun y ym=>mem_image_of_mem date ym)]
  calc D.card = _ := count.symm
       _ ≤ ∑_i∈D.image date,2 := sum_le_sum (fun i _=>width i)
       _ = 2*(D.image date).card := by simp [Nat.mul_comm]


/-- A complete spatially and temporally aggregated ledger. Each physical
root and each unpaired fine-packet observation is offered to at most one
candidate packet on the same original date. -/
theorem total (mono : Monotone f) (one : H.Singles f) (K : Nat) :
    (K+1)*Y.card ≤ 2*((K+1)*((Y.image (H.fineOrigin f Z)).card*(3+3*(K.log2+1))+
      ∑i,(((H.step i).selectedSingles (H.entrants f Z i)).image (H.fineOrigin f Z)).card)+
      ∑i,(H.step i).roots.card) := by
  let D:=G H f Z Y
  let colors:=Y.image (H.fineOrigin f Z)
  let fee:=fun p i=>H.billException (D p) date i
  let mass:=fun p i=>(H.billGround (D p) date i).card
  let real:=fun i=>((H.step i).selectedSingles (H.entrants f Z i)).image (H.fineOrigin f Z)
  let c:=3+3*(K.log2+1)
  have fit (p:Pkt) :
      (K+1)*(D p).card ≤ 2*((K+1)*(c+∑i,fee p i)+∑i,mass p i) := by
    have one_:=Nat.mul_le_mul_left (K+1) (protected_.days mono p)
    rw [←Nat.mul_left_comm] at one_
    exact one_.trans (Nat.mul_le_mul_left 2 (protected_.native_bound mono one p K))
  have fees (i:Fin n) : (∑p∈colors,fee p i) ≤ (real i).card := by
    have bound:=sum_le_sum (s:=colors) (fun p _=>protected_.exception_fiber mono one p i)
    have smaller:(colors.filter (fun p=>p∈real i)).card≤(real i).card:=
      card_le_card (fun _ m=>(mem_filter.1 m).2)
    calc (∑p∈colors,fee p i) ≤ ∑p∈colors,if p∈real i then 1 else 0 := bound
         _ = (colors.filter (fun p=>p∈real i)).card := by rw [Finset.card_eq_sum_ones,Finset.sum_filter]
         _ ≤ _ := smaller
  have roots (i:Fin n) : (∑p∈colors,mass p i) ≤ (H.step i).roots.card := by
    have upper:=sum_le_sum (s:=colors) (fun p _=>card_le_card (protected_.ground_fiber mono one p i))
    rw [sum_card_fiberwise_eq_card_filter] at upper
    exact upper.trans (card_filter_le ..)
  have endFees:=sum_le_sum (s:=univ) (fun i _=>fees i)
  have endRoots:=sum_le_sum (s:=univ) (fun i _=>roots i)
  rw [sum_comm] at endFees endRoots
  have all_:=sum_le_sum (s:=colors) (fun p _=>fit p)
  simp only [←mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at all_
  have number : (∑p∈colors,(D p).card)=Y.card := by
    change (∑p∈Y.image (H.fineOrigin f Z),(Y.filter (fun y=>H.fineOrigin f Z y=p)).card)=_
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.2 (fun y ym=>mem_image_of_mem _ ym)]
  rw [number] at all_
  exact all_.trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left endFees _)) endRoots))

end Protected
end Sweep
end
end SplayLaminar.Packet

#print axioms SplayLaminar.Packet.Sweep.Protected.total
