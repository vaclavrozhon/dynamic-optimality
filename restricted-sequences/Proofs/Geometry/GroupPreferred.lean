import Geometry.GroupTurn

/-! Preferred-path contraction measured on fixed spatial parts. The first
level is paid by actual under-threshold deletions and the second by the two
strict record lists in each path block. -/
namespace DequeSplit
open DequeHeights

def GroupPhase (gs : List Span) (div : Division) (T : Tree) (b : Nat) (d : Tiers) : Prop :=
  ∃p : Program,DequeUnderBoth.Legal (tops (coarse d)) p ∧ p.length=d.length ∧
    T.groupCost (raw d).flatten b gs≤coefficient*T.offPieces div b+
      bank (coarse d)+2*DequeUnderBoth.cost (tops (coarse d)) p

private theorem count_tiers (d : Tiers) (h : ∀c∈d,c≠[]) : d.length≤d.flatten.length := by
  induction d with
  | nil => simp
  | cons c d ih =>
    have yes := List.length_pos_iff.mpr (h c (by simp))
    have rest := ih (fun c m=>h c (by simp [m]))
    simp only [List.length_cons,List.flatten_cons,List.length_append]; omega

theorem group_phase_bound {gs N div T b d} (pol : Policy gs N div) (lim : b+T.size≤N)
    (fit : TierFits div T b d) (phase : GroupPhase gs div T b d) :
    T.groupCost (raw d).flatten b gs≤coefficient*T.allPieces div b := by
  obtain ⟨p,pok,len,charged⟩ := phase
  obtain ⟨_,pos,_⟩ := tier_sizes_pos pol lim fit
  have le := count_tiers d pos
  have time : (tops (coarse d)).length=d.length := by simp [tops,coarse]
  have priceBound := DequeUnderBoth.cost_linear (tops (coarse d)) p pok (len.trans time.symm)
  rw [time,len] at priceBound
  have bound := Nat.mul_le_mul_left DequeUnderBoth.coefficient (show d.length+d.length≤d.flatten.length+d.flatten.length by omega)
  have core := bank_le (coarse d)
  have cf : (coarse d).flatten.length=d.flatten.length := by rw [coarse_flat_tiers]; exact List.length_map _
  rw [cf] at core
  rw [Tree.pieces_sum,←fit,pieces_length,Nat.mul_add]
  have eq : coefficient*d.flatten.length=2*d.flatten.length+2*(DequeUnderBoth.coefficient*(d.flatten.length+d.flatten.length)) := by
    simp only [coefficient,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]; omega
  rw [eq]; omega

private theorem lift_desc {s : Int} {T : Tree} {ys : List Int} (older : ∀v∈ys,v≤s)
    (anc : ∀t∈T.times,s<t) : T.Fresh ys := by
  intro t m v hv; have := anc t m; have := older v hv; omega

private theorem complete_child {gs N div} (pol : Policy gs N div) (T : Tree) (b : Nat) (ys : List Int)
    (len : ys.length=T.size) (lim : b+T.size≤N) (ord : T.ordered) (fresh : T.Fresh ys)
    (ih : ∀(base : Nat) (d : Tiers),base+T.size≤N→TierFits div T base d→T.ordered→T.Fresh (raw d).flatten→GroupPhase gs div T base d) :
    T.groupCost ys b gs≤coefficient*T.allPieces div b := by
  obtain ⟨d,fit,e⟩ := tier_exists pol T b ys len
  have h := group_phase_bound pol lim fit (ih b d lim fit ord (e ▸ fresh))
  rwa [e] at h

set_option maxHeartbeats 1300000 in
theorem group_phase {gs N div} (pol : Policy gs N div) (T : Tree) (b : Nat) (d : Tiers) (lim : b+T.size≤N)
    (fit : TierFits div T b d) (ord : T.ordered) (fresh : T.Fresh (raw d).flatten) : GroupPhase gs div T b d := by
  induction T generalizing b d with
  | nil =>
    cases d with
    | nil => exact ⟨[],trivial,rfl,by simp [Tree.groupCost,Tree.rows,Tree.offPieces,bank,coarse,DequeUnderBoth.cost]⟩
    | cons c d => simp [TierFits,tierSizes,Tree.parts] at fit
  | node l s dir r ih jh =>
    have old := fresh s (by simp [Tree.times])
    have lf : ∀t∈l.times,s<t := fun t m=>ord.1 t (List.mem_append_left _ m)
    have rf : ∀t∈r.times,s<t := fun t m=>ord.1 t (List.mem_append_right _ m)
    have llim : b+l.size≤N := by simp [Tree.size] at lim; omega
    have rlim : b+l.size+1+r.size≤N := by simp [Tree.size] at lim; omega
    cases dir with
    | true =>
      obtain ⟨L,x,rs,rfl,wl,fitR⟩ := fits_left fit
      rw [left_raw] at old
      have ⟨rp,rn,_,nr⟩ := tier_sizes_pos pol rlim fitR
      have non := nonempty_raw rn rp
      have fL : ∀v∈L.flatten,v<s := fun v m=>old v (List.mem_append_left _ m)
      have fR : ∀v∈(raw rs).flatten,v<s := fun v m=>old v (List.mem_append_right _ (List.mem_cons_of_mem _ m))
      have frC := coarse_fresh rs rp fR
      have Llen : L.flatten.length=l.size := by simpa [sizes,List.length_flatten,pol.total] using congrArg List.sum wl
      have lowL := scanBack_upper (b:=x) fL
      have lowR := scan_upper (b:=x) fR
      have light := complete_child pol l b (scanBack s x L.flatten) (by simp [scanBack,Llen]) llim ord.2.1 (lift_desc lowL lf) ih
      have pnext : (raw (tierUp s x rs)).flatten=scanFrom s x (raw rs).flatten := by rw [tierUp_raw s x rs rp,flatten_up s x (raw rs) non]
      have q := jh _ _ rlim (tierFits_up fitR s x) ord.2.2 (pnext ▸ lift_desc lowR rf)
      obtain ⟨p,pok,len,bill⟩ := q
      have nextC := tierUp_coarse s x rs rp fR
      have bridge := left_turn pol lim fit old
      dsimp only at bridge
      have le : x≤top (tops L++[x]) := le_top (by simp)
      have update : DequeUnderBoth.step s false x (tops (coarse ((L++[[x]])::rs)))=tops (coarse (tierUp s x rs)) := by
        rw [nextC,tops_up _ _ _ (nonempty_coarse rn) frC,left_coarse]
        unfold tops at le ⊢
        simp [DequeUnderBoth.step,DequeUnderAbs.step,Int.min_eq_left le]
      obtain ⟨ppr,pnn,_⟩ := tier_sizes_pos pol lim fit
      have sf := fresh_tops s _ (nonempty_coarse pnn) (coarse_fresh _ ppr (by rwa [left_raw]))
      have newN : (tierUp s x rs).length=rs.length := by simpa [tierSizes] using congrArg List.length (tierSizes_up s x rs)
      refine ⟨(s,false,x)::p,⟨sf,by simp [tops,coarse],update ▸ pok⟩,by simp [len,newN],?_⟩
      rw [DequeUnderBoth.cost,update,left_raw,Tree.groupCost_split _ _ _ _ _ _ _ _ _ Llen]
      rw [pnext] at bill
      change _ ≤ coefficient*(l.allPieces div b+r.offPieces div (b+l.size+1))+_+_
      rw [Nat.mul_add]; dsimp only; omega
    | false =>
      obtain ⟨ls,x,R,rfl,fitL,wr⟩ := fits_right fit
      simp only [List.singleton_append] at fit old ⊢
      rw [right_raw] at old
      have ⟨lp,ln,_,nl⟩ := tier_sizes_pos pol llim fitL
      have non := nonempty_raw ln lp
      have fL : ∀v∈(raw ls).flatten,v<s := fun v m=>old v (List.mem_append_left _ m)
      have fR : ∀v∈R.flatten,v<s := fun v m=>old v (List.mem_append_right _ (List.mem_cons_of_mem _ m))
      have frC := coarse_fresh ls lp fL
      have Rlen : R.flatten.length=r.size := by simpa [sizes,List.length_flatten,pol.total] using congrArg List.sum wr
      have lowL := scanBack_upper (b:=x) fL
      have lowR := scan_upper (b:=x) fR
      have light := complete_child pol r (b+l.size+1) (scanFrom s x R.flatten) (by simp [Rlen]) rlim ord.2.2 (lift_desc lowR rf) jh
      have pnext : (raw (tierDown s x ls)).flatten=scanBack s x (raw ls).flatten := by rw [tierDown_raw s x ls lp,flatten_down s x (raw ls) non]; rfl
      have q := ih _ _ llim (tierFits_down fitL s x) ord.2.1 (pnext ▸ lift_desc lowL lf)
      obtain ⟨p,pok,len,bill⟩ := q
      have nextC := tierDown_coarse s x ls lp fL
      have bridge := right_turn pol lim fit old
      dsimp only at bridge
      have le : x≤top (x::tops R) := le_top (by simp)
      have update : DequeUnderBoth.step s true x (tops (coarse (ls++[[x]::R])))=tops (coarse (tierDown s x ls)) := by
        rw [nextC,tops_down _ _ _ (nonempty_coarse ln) frC,right_coarse]
        unfold tops at le ⊢
        simp [DequeUnderBoth.step,DequeUnderAbs.step,Int.min_eq_left le]
      obtain ⟨ppr,pnn,_⟩ := tier_sizes_pos pol lim fit
      have sf := fresh_tops s _ (nonempty_coarse pnn) (coarse_fresh _ ppr (by rwa [right_raw]))
      have newN : (tierDown s x ls).length=ls.length := by simpa [tierSizes] using congrArg List.length (tierSizes_down s x ls)
      refine ⟨(s,true,x)::p,⟨sf,by simp [tops,coarse],update ▸ pok⟩,by simp [len,newN],?_⟩
      rw [DequeUnderBoth.cost,update,right_raw,Tree.groupCost_split _ _ _ _ _ _ _ _ _ nl]
      rw [pnext] at bill
      change _ ≤ coefficient*(l.offPieces div b+r.allPieces div (b+l.size+1))+_+_
      rw [Nat.mul_add]; dsimp only; omega

/-- Total row/part incidences for the genuine split execution. Each detached
subtree pays only for its number of homogeneous pieces. -/
theorem group_bound {gs N div} (pol : Policy gs N div) (T : Tree) (xs : List Int) (b : Nat)
    (n : xs.length=T.size) (lim : b+T.size≤N) (ord : T.ordered) (fresh : T.Fresh xs) :
    T.groupCost xs b gs≤coefficient*(T.allPieces div b) :=
  complete_child pol T b xs n lim ord fresh (group_phase pol T)

end DequeSplit
