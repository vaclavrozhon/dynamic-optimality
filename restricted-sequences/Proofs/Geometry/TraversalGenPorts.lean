import Geometry.TraversalPorts

/-! A generalized split on proxy leaves lifts to a generalized split on
the true retained owners. It preserves independently lowered inward
cutoffs on each ray. Ranks for the two executions may start separately. -/
namespace DequeSplit.Fringe.Cut
open DequeHeights DequeSplit

def joinCeilings (p : Nat) (lo ro : Int) (L R : Ceilings) : Ceilings :=
  ⟨fun k => if k<p then L.left k else if p<k then R.left k else lo,
   fun k => if k<p then L.right k else if p<k then R.right k else ro⟩

theorem gen_lift_high (F : Cut) (D : Ceilings) (hs : List Int) (i b : Nat)
    (dim : hs.length=F.coarse.size) (ord : F.coarse.ordered) (fresh : F.coarse.Fresh hs) :
    ∃C : Ceilings, F.coarse.genCost D hs i ≤
      3*F.high.genCost C (tops (F.owned hs)) b + F.ports := by
  induction F generalizing hs i b with
  | empty =>
    exact ⟨D,by simp [coarse, Tree.genCost, Tree.genRows]⟩
  | port l s d r =>
    obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions hs 0 0 (by simpa [coarse,Tree.size] using dim)
    have eL := List.length_eq_zero_iff.mp nl
    have eR := List.length_eq_zero_iff.mp nr
    exact ⟨D, by simp [eL,eR,coarse,high,ports,owned,ownedWidths,cut,Tree.genCost,Tree.genRows,Tree.size,marks,scanBack,scanFrom]⟩
  | node l s dir r ih jh =>
    obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions hs _ _ dim
    have f := fresh s (by simp [coarse,Tree.times])
    have fl : ∀v∈L,v<s := fun v m=>f v (by simp [m])
    have fr : ∀v∈R,v<s := fun v m=>f v (by simp [m])
    have hl : ∀t∈l.coarse.times,s<t := fun t m=>ord.1 t (List.mem_append_left _ m)
    have hr : ∀t∈r.coarse.times,s<t := fun t m=>ord.1 t (List.mem_append_right _ m)
    let q := i+l.coarse.size
    let lo := min (D.left q) x
    let ro := min (D.right q) x
    let p := b+l.high.size
    obtain ⟨CL,left⟩ := ih (scanBack s lo L) i b (by simpa [scanBack] using nl)
      ord.2.1 (after_fresh_back fl hl)
    obtain ⟨CR,right⟩ := jh (scanFrom s ro R) (q+1) (p+1) (by simpa using nr)
      ord.2.2 (after_fresh fr hr)
    let J := joinCeilings p lo ro CL CR
    let P := tops (l.owned L)
    let Q := tops (r.owned R)
    let y := top (l.lip L++x::r.lip R)
    have low : x≤y := le_top (by simp)
    have ll : min (J.left p) y = lo := by
      change min (if p<p then _ else if p<p then _ else lo) y=lo
      simp only [Nat.lt_irrefl, ite_false]
      exact Int.min_eq_left (Int.le_trans (Int.min_le_right _ _) low)
    have rr : min (J.right p) y = ro := by
      change min (if p<p then _ else if p<p then _ else ro) y=ro
      simp only [Nat.lt_irrefl, ite_false]
      exact Int.min_eq_left (Int.le_trans (Int.min_le_right _ _) low)
    have nP : P.length=l.high.size := by
      simpa [P,tops,sizes,owned_num] using congrArg List.length (owned_spec l L nl).1
    have cgl : l.high.genCost CL (scanBack s lo P) b=l.high.genCost J (scanBack s lo P) b := by
      apply genCost_congr
      intro k _ hi
      simp [J,joinCeilings,show k<p from hi]
    have cgr : r.high.genCost CR (scanFrom s ro Q) (p+1)=r.high.genCost J (scanFrom s ro Q) (p+1) := by
      apply genCost_congr
      intro k lower _
      simp [J,joinCeilings,show ¬k<p by omega,show p<k by omega]
    rw [owned_top_down l L s lo nl fl,cgl] at left
    rw [owned_top_up r R s ro nr fr,cgr] at right
    have feel := owned_fee_down l L s lo nl fl
    have feer := owned_fee_up r R s ro nr fr
    change (scanBack s lo L).count s≤l.satellite+3*(scanBack s lo P).count s at feel
    change (scanFrom s ro R).count s≤r.satellite+3*(scanFrom s ro Q).count s at feer
    have a := sat_le l
    have e := sat_le r
    refine ⟨J,?_⟩
    rw [coarse,Tree.genCost_split _ _ _ _ _ _ _ _ _ nl,owned_node _ _ _ _ _ _ _ nl nr,high,ports]
    have topJoin : tops (l.owned L ++ (l.lip L++x::r.lip R)::r.owned R)=P++y::Q := by simp [tops,P,Q,y]
    rw [topJoin, Tree.genCost_split _ _ _ _ _ _ _ _ _ nP]
    dsimp only
    change 1+(scanBack s lo L).count s+(scanFrom s ro R).count s+
      l.coarse.genCost D (scanBack s lo L) i+r.coarse.genCost D (scanFrom s ro R) (q+1) ≤
      3*(1+(scanBack s (min (J.left p) y) P).count s+(scanFrom s (min (J.right p) y) Q).count s+
        l.high.genCost J (scanBack s (min (J.left p) y) P) b+
        r.high.genCost J (scanFrom s (min (J.right p) y) Q) (p+1))+(l.ports+r.ports)
    rw [ll,rr]
    omega
end DequeSplit.Fringe.Cut
