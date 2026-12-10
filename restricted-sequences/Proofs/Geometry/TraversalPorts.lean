import Geometry.TraversalPrune
import Geometry.TraversalTree

/-! Group a retained vertex with its adjacent terminal proxies. This section
keeps their separate heights, so a retained pivot may scan from a height
below the maximum of its group. -/
namespace DequeSplit.Fringe
open DequeHeights DequeSplit

namespace Cut

def satellite : Cut → Nat
  | .port _ _ _ _ => 1
  | _ => 0

def lip : Cut → List Int → List Int
  | .port _ _ _ _,xs => xs
  | _,_ => []

def ownedWidths : Cut → List Nat
  | .empty | .port _ _ _ _ => []
  | .node l _ _ r => l.ownedWidths ++ (l.satellite+1+r.satellite) :: r.ownedWidths

def owned (F : Cut) (xs : List Int) := cut F.ownedWidths xs

theorem sat_le (F : Cut) : F.satellite≤1 := by cases F <;> simp [satellite]

theorem owned_num (F : Cut) : F.ownedWidths.length=F.high.size := by
  induction F <;> simp_all [ownedWidths,high,Tree.size] <;> omega

theorem owned_area (F : Cut) : F.ownedWidths.sum+F.satellite=F.coarse.size := by
  induction F <;> simp_all [ownedWidths,satellite,coarse,Tree.size] <;> omega

theorem owned_widths (F : Cut) : ∀u∈F.ownedWidths,0<u ∧ u≤3 := by
  induction F with
  | empty | port => simp [ownedWidths]
  | node l s d r ih jh =>
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact ih _ h
    · rcases List.mem_cons.mp h with rfl|h
      · have := sat_le l; have := sat_le r; omega
      · exact jh u h

theorem lip_len (F : Cut) (xs : List Int) (n : xs.length=F.coarse.size) :
    (F.lip xs).length=F.satellite := by
  cases F <;> simp_all [lip,satellite,coarse,Tree.size]

theorem owned_spec (F : Cut) (xs : List Int) (n : xs.length=F.coarse.size) :
    sizes (F.owned xs)=F.ownedWidths ∧
    ((F.owned xs).flatten++F.lip xs=xs) ∧ (F.lip xs++(F.owned xs).flatten=xs) := by
  cases F with
  | empty =>
    have e : xs=[] := List.length_eq_zero_iff.mp (by simpa [coarse,Tree.size] using n)
    simp [e,owned,ownedWidths,cut,sizes,lip]
  | port => simp [owned,ownedWidths,cut,sizes,lip]
  | node l s d r =>
    have area := owned_area (.node l s d r)
    simp only [satellite,Nat.add_zero] at area
    have sp := cut_spec (node l s d r).ownedWidths xs (n.trans area.symm)
    simpa [owned,lip] using sp

theorem owned_node (l r : Cut) (s x : Int) (d : Bool) (L R : List Int)
    (nl : L.length=l.coarse.size) (nr : R.length=r.coarse.size) :
    (node l s d r).owned (L++x::R) =
      l.owned L ++ (l.lip L ++ x :: r.lip R) :: r.owned R := by
  let B := l.owned L ++ (l.lip L++x::r.lip R) :: r.owned R
  have el := owned_spec l L nl
  have er := owned_spec r R nr
  have wid : sizes B=(node l s d r).ownedWidths := by
    simp [B,sizes,ownedWidths,show (l.owned L).map List.length=_ from el.1,
       show (r.owned R).map List.length=_ from er.1,lip_len _ _ nl,lip_len _ _ nr,Nat.add_assoc]
    omega
  have flat : B.flatten=L++x::R := by
    simp only [B,List.flatten_append,List.flatten_cons]
    rw [List.append_assoc,List.cons_append,er.2.2,←List.append_assoc,el.2.1]
  rw [owned,←flat,←wid,cut_unpack]

theorem owned_after_up (F : Cut) (s x : Int) (R : List Int) (n : R.length=F.coarse.size) :
    F.owned (scanFrom s x R)=up s x (F.owned R) := by
  cases F with
  | empty | port => simp [owned,ownedWidths,cut,up]
  | node l d dir r =>
    let f := node l d dir r
    have sp := owned_spec f R n
    have eq : (f.owned R).flatten=R := by simpa [f,lip] using sp.2.1
    have non : ∀c∈f.owned R,c≠[] := by
      intro c m e
      have h : c.length∈sizes (f.owned R) := List.mem_map_of_mem m
      rw [sp.1] at h
      have := (owned_widths f c.length h).1
      simp [e] at this
    have h := cut_unpack (up s x (f.owned R))
    rw [sizes_up,sp.1,flatten_up _ _ _ non,eq] at h
    exact h

theorem owned_after_down (F : Cut) (s x : Int) (R : List Int) (n : R.length=F.coarse.size) :
    F.owned (scanBack s x R)=down s x (F.owned R) := by
  cases F with
  | empty | port => simp [owned,ownedWidths,cut,down,flip,up]
  | node l d dir r =>
    let f := node l d dir r
    have sp := owned_spec f R n
    have eq : (f.owned R).flatten=R := by simpa [f,lip] using sp.2.1
    have non : ∀c∈f.owned R,c≠[] := by
      intro c m e
      have h : c.length∈sizes (f.owned R) := List.mem_map_of_mem m
      rw [sp.1] at h
      have := (owned_widths f c.length h).1
      simp [e] at this
    have h := cut_unpack (down s x (f.owned R))
    rw [sizes_down,sp.1,flatten_down _ _ _ non,eq] at h
    exact h


theorem owned_non (F : Cut) (xs : List Int) (n : xs.length=F.coarse.size) :
    ∀c∈F.owned xs,c≠[] := by
  intro c hc eq
  have mem : c.length∈sizes (F.owned xs) := List.mem_map_of_mem hc
  rw [(owned_spec F xs n).1] at mem
  have h := (owned_widths F c.length mem).1
  simp [eq] at h

theorem owned_small (F : Cut) (xs : List Int) (n : xs.length=F.coarse.size) :
    ∀c∈F.owned xs,c.length≤3 := by
  intro c hc
  have mem : c.length∈sizes (F.owned xs) := List.mem_map_of_mem hc
  rw [(owned_spec F xs n).1] at mem
  exact (owned_widths F c.length mem).2

private theorem scaled_up (s b : Int) (cs : Blocks) (non : ∀c∈cs,c≠[])
    (small : ∀c∈cs,c.length≤3) (fresh : ∀v∈cs.flatten,v<s) :
    (scanFrom s b cs.flatten).count s ≤ 3*(scanFrom s b (tops cs)).count s := by
  induction cs generalizing b with
  | nil => simp [tops,scanFrom]
  | cons c cs ih =>
    have nc := non c (by simp)
    have fc : ∀v∈c,v<s := fun v m=>fresh v (by simp [m])
    have step := top_count s b c nc fc
    rw [top_up_one s b c nc fc] at step
    have bounded : (scanFrom s b c).count s ≤ 3 := by
      calc
        _ ≤ (scanFrom s b c).length := List.count_le_length
        _ ≤ _ := by simpa using small c (by simp)
    have rest := ih (max b (top c)) (fun d m=>non d (by simp [m]))
      (fun d m=>small d (by simp [m])) (fun v m=>fresh v (by simp [m]))
    simp only [List.flatten_cons,scan_append,List.count_append,List.foldl_max_eq_max nc,
      ←top_eq nc,tops,List.map_cons,scanFrom] at ⊢
    have lt := fc _ (top_mem nc)
    by_cases hit : b<top c
    · simp only [hit,ite_true,List.count_cons_self,Int.max_eq_right (Int.le_of_lt hit)] at *
      dsimp [tops] at rest
      omega
    · simp only [hit,ite_false,List.count_cons,beq_iff_eq,show top c≠s by omega,
        Int.max_eq_left (Int.not_lt.mp hit)] at *
      dsimp [tops] at rest
      split at step <;> omega

private theorem scaled_down (s b : Int) (cs : Blocks) (non : ∀c∈cs,c≠[])
    (small : ∀c∈cs,c.length≤3) (fresh : ∀v∈cs.flatten,v<s) :
    (scanBack s b cs.flatten).count s ≤ 3*(scanBack s b (tops cs)).count s := by
  have n : ∀c∈flip cs,c≠[] := by
    intro c m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    simpa using non d (List.mem_reverse.mp md)
  have w : ∀c∈flip cs,c.length≤3 := by
    intro c m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    simpa using small d (List.mem_reverse.mp md)
  simpa [scanBack] using scaled_up s b (flip cs) n w (by simpa using fresh)

private theorem gen_congr (T : Tree) (C D : Ceilings) (hs : List Int) (b : Nat)
    (agree : ∀k,b≤k → k<b+T.size → C.left k=D.left k ∧ C.right k=D.right k) :
    T.genRows C hs b=T.genRows D hs b := by
  induction T generalizing hs b with
  | nil => rfl
  | node l s d r ih jh =>
    have pos := agree (b+l.size) (by omega) (by simp [Tree.size]; omega)
    simp only [Tree.genRows,pos.1,pos.2]
    congr 2
    · apply ih
      intro k lo hi
      exact agree k lo (by simp [Tree.size]; omega)
    · apply jh
      intro k lo hi
      exact agree k (by omega) (by simp [Tree.size]; omega)

def ports : Cut → Nat
  | .empty => 0
  | .port _ _ _ _ => 1
  | .node l _ _ r => l.ports+r.ports

private theorem owned_fresh (F : Cut) (xs : List Int) (s : Int) (n : xs.length=F.coarse.size)
    (low : ∀v∈xs,v<s) : ∀v∈(F.owned xs).flatten,v<s := by
  intro v m
  apply low
  rw [←(owned_spec F xs n).2.1]
  exact List.mem_append_left _ m

theorem owned_top_up (F : Cut) (xs : List Int) (s x : Int)
    (n : xs.length=F.coarse.size) (low : ∀v∈xs,v<s) :
    tops (F.owned (scanFrom s x xs))=scanFrom s x (tops (F.owned xs)) := by
  rw [owned_after_up F s x xs n,tops_up _ _ _ (owned_non F xs n) (owned_fresh F xs s n low)]

theorem owned_top_down (F : Cut) (xs : List Int) (s x : Int)
    (n : xs.length=F.coarse.size) (low : ∀v∈xs,v<s) :
    tops (F.owned (scanBack s x xs))=scanBack s x (tops (F.owned xs)) := by
  rw [owned_after_down F s x xs n,tops_down _ _ _ (owned_non F xs n) (owned_fresh F xs s n low)]
  rfl

theorem owned_fee_up (F : Cut) (xs : List Int) (s x : Int)
    (n : xs.length=F.coarse.size) (low : ∀v∈xs,v<s) :
    (scanFrom s x xs).count s ≤ F.satellite+3*(scanFrom s x (tops (F.owned xs))).count s := by
  have h := scaled_up s x (F.owned xs) (owned_non F xs n) (owned_small F xs n)
    (owned_fresh F xs s n low)
  cases F with
  | empty =>
    have e : xs=[] := List.length_eq_zero_iff.mp n
    simp [e,scanFrom]
  | port =>
    have b : (scanFrom s x xs).count s≤xs.length := by
      calc
        _ ≤ (scanFrom s x xs).length := List.count_le_length
        _ = _ := by simp
    simp [satellite,coarse,Tree.size] at n ⊢
    omega
  | node l t d r =>
    have z := (owned_spec (.node l t d r) xs n).2.1
    simp only [lip,List.append_nil] at z
    simpa [satellite,z] using h

theorem owned_fee_down (F : Cut) (xs : List Int) (s x : Int)
    (n : xs.length=F.coarse.size) (low : ∀v∈xs,v<s) :
    (scanBack s x xs).count s ≤ F.satellite+3*(scanBack s x (tops (F.owned xs))).count s := by
  have h := scaled_down s x (F.owned xs) (owned_non F xs n) (owned_small F xs n)
    (owned_fresh F xs s n low)
  cases F with
  | empty =>
    have e : xs=[] := List.length_eq_zero_iff.mp n
    simp [e,scanBack,scanFrom]
  | port =>
    have b : (scanBack s x xs).count s≤xs.length := by
      calc
        _ ≤ (scanBack s x xs).length := List.count_le_length
        _ = _ := by simp [scanBack]
    simp [satellite,coarse,Tree.size] at n ⊢
    omega
  | node l t d r =>
    have z := (owned_spec (.node l t d r) xs n).2.1
    simp only [lip,List.append_nil] at z
    simpa [satellite,z] using h

theorem genCost_congr (T : Tree) (C D : Ceilings) (hs : List Int) (b : Nat)
    (agree : ∀k,b≤k → k<b+T.size → C.left k=D.left k ∧ C.right k=D.right k) :
    T.genCost C hs b=T.genCost D hs b := by
  simp only [Tree.genCost,gen_congr T C D hs b agree]

private def join (p : Nat) (z : Int) (C D : Ceilings) : Ceilings :=
  ⟨fun k => if k<p then C.left k else if p<k then D.left k else z,
   fun k => if k<p then C.right k else if p<k then D.right k else z⟩

/-- From exactly the inherited grouped heights, the contracted fringe
can be paid by three times one independent-cutoff execution on its high
tree and one separate query per terminal proxy. -/
theorem lift_high (F : Cut) (hs : List Int) (b : Nat)
    (dim : hs.length=F.coarse.size) (ord : F.coarse.ordered) (fresh : F.coarse.Fresh hs) :
    ∃C : Ceilings,F.coarse.cost hs ≤ 3*F.high.genCost C (tops (F.owned hs)) b + F.ports := by
  induction F generalizing hs b with
  | empty =>
    exact ⟨⟨fun _=>0,fun _=>0⟩,by simp [coarse,Tree.cost]⟩
  | port l s d r =>
    have n : hs.length=1 := by simpa [coarse,Tree.size] using dim
    obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions hs 0 0 (by omega)
    have el := List.length_eq_zero_iff.mp nl
    have er := List.length_eq_zero_iff.mp nr
    exact ⟨⟨fun _=>0,fun _=>0⟩,by simp [el,er,coarse,Tree.cost,scanFrom,Tree.size,ports]⟩
  | node l s d r ih jh =>
    obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions hs _ _ dim
    have f := fresh s (by simp [coarse,Tree.times])
    have fl : ∀v∈L,v<s := fun v m=>f v (by simp [m])
    have fr : ∀v∈R,v<s := fun v m=>f v (by simp [m])
    have hl : ∀t∈l.coarse.times,s<t := fun t m=>ord.1 t (List.mem_append_left _ m)
    have hr : ∀t∈r.coarse.times,s<t := fun t m=>ord.1 t (List.mem_append_right _ m)
    let p := b+l.high.size
    obtain ⟨C,left⟩ := ih (scanBack s x L) b (by simpa [scanBack] using nl)
      ord.2.1 (after_fresh_back fl hl)
    obtain ⟨D,right⟩ := jh (scanFrom s x R) (p+1) (by simpa using nr)
      ord.2.2 (after_fresh fr hr)
    let J := join p x C D
    let P := tops (l.owned L)
    let Q := tops (r.owned R)
    let y := top (l.lip L++x::r.lip R)
    have low : x≤y := le_top (by simp)
    have cl : J.left p=x := by simp [J,join]
    have cr : J.right p=x := by simp [J,join]
    have nP : P.length=l.high.size := by
      have h := congrArg List.length (owned_spec l L nl).1
      simpa [P,tops,sizes,owned_num] using h
    have cgl : l.high.genCost C (scanBack s x P) b=l.high.genCost J (scanBack s x P) b := by
      apply genCost_congr
      intro k lo hi
      simp [J,join,show k<p from hi]
    have cgr : r.high.genCost D (scanFrom s x Q) (p+1)=r.high.genCost J (scanFrom s x Q) (p+1) := by
      apply genCost_congr
      intro k lo hi
      simp [J,join,show ¬k<p by omega,show p<k by omega]
    rw [owned_top_down l L s x nl fl] at left
    rw [owned_top_up r R s x nr fr] at right
    change l.coarse.cost _ ≤ 3*l.high.genCost C (scanBack s x P) b+l.ports at left
    change r.coarse.cost _ ≤ 3*r.high.genCost D (scanFrom s x Q) (p+1)+r.ports at right
    rw [cgl] at left
    rw [cgr] at right
    have feel := owned_fee_down l L s x nl fl
    have feer := owned_fee_up r R s x nr fr
    change (scanBack s x L).count s≤l.satellite+3*(scanBack s x P).count s at feel
    change (scanFrom s x R).count s≤r.satellite+3*(scanFrom s x Q).count s at feer
    have a := sat_le l
    have e := sat_le r
    refine ⟨J,?_⟩
    rw [coarse,Tree.cost_split _ _ _ _ _ _ _ nl,owned_node _ _ _ _ _ _ _ nl nr,high,ports]
    have topJoin : tops (l.owned L ++ (l.lip L++x::r.lip R)::r.owned R)=P++y::Q := by
      simp [tops,P,Q,y]
    rw [topJoin]
    change 1+(scanBack s x L).count s+(scanFrom s x R).count s+l.coarse.cost (scanBack s x L)+
      r.coarse.cost (scanFrom s x R) ≤ 3*(Tree.node l.high s d r.high).genCost J
      (P++y::Q) b+(l.ports+r.ports)
    rw [Tree.genCost_split _ _ _ _ _ _ _ _ _ nP]
    dsimp only
    change _ ≤ 3*(1+(scanBack s (min (J.left p) y) P).count s+
      (scanFrom s (min (J.right p) y) Q).count s+
      l.high.genCost J (scanBack s (min (J.left p) y) P) b+
      r.high.genCost J (scanFrom s (min (J.right p) y) Q) (p+1))+(l.ports+r.ports)
    rw [cl,cr,Int.min_eq_left low]
    omega

theorem ports_le (F : Cut) : F.ports≤2*F.high.size+F.satellite := by
  induction F with
  | empty | port => simp [ports,high,satellite,Tree.size]
  | node l s d r ih jh =>
    have := sat_le l
    have := sat_le r
    simp only [ports,high,Tree.size,satellite]
    omega

theorem coarse_time (F : Cut) {t : Int} (m : t∈F.coarse.times) : t∈F.fine.times := by
  induction F with
  | empty => simpa [coarse,fine] using m
  | port => simp_all [coarse,fine,Tree.times]
  | node l s d r ih jh =>
    simp only [coarse,Tree.times,List.mem_cons,List.mem_append] at m
    simp only [fine,Tree.times,List.mem_cons,List.mem_append]
    exact m.imp_right (Or.imp ih jh)

theorem coarse_ordered (F : Cut) (ord : F.fine.ordered) : F.coarse.ordered := by
  induction F with
  | empty => trivial
  | port => simp [coarse,Tree.ordered,Tree.times]
  | node l s d r ih jh =>
    refine ⟨?_,ih ord.2.1,jh ord.2.2⟩
    intro t m
    apply ord.1
    exact List.mem_append.mpr ((List.mem_append.mp m).imp (coarse_time l) (coarse_time r))

theorem coarse_fresh (F : Cut) (hs : List Int) (n : hs.length=F.fine.size)
    (fresh : F.fine.Fresh hs) : F.coarse.Fresh (tops (F.parts hs)) := by
  intro t mt x mx
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp mx
  apply fresh t (coarse_time F mt)
  rw [←(parts_spec n).2]
  exact List.mem_flatten.mpr ⟨c,m,top_mem (parts_non n c m)⟩

/-- A whole physical split and its inherited descendant work compared
with a single, realizable generalized execution on the retained tree. -/
theorem contraction_high (F : Cut) (hs : List Int) (b : Nat)
    (n : hs.length=F.fine.size) (ord : F.fine.ordered) (fresh : F.fine.Fresh hs) :
    ∃C : Ceilings,F.fine.cost hs ≤ F.internal hs + bank (F.parts hs) +
      6*F.high.genCost C (tops (F.owned (tops (F.parts hs)))) b + 2*F.ports := by
  have dims : (tops (F.parts hs)).length=F.coarse.size := by
    simpa [tops,sizes] using congrArg List.length (parts_spec n).1
  obtain ⟨C,h⟩ := lift_high F (tops (F.parts hs)) b dims (coarse_ordered F ord)
    (coarse_fresh F hs n fresh)
  refine ⟨C,?_⟩
  have charge := contraction F hs n ord fresh
  omega

end Cut
end DequeSplit.Fringe
