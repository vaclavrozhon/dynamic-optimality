import Geometry.TraversalMacroCalendar
import Geometry.TraversalExtremal

/-! A source-sample tariff for arbitrary selected physical recipients.
Within a single source/signature cell every recipient except the last
is its physical key's first occurrence under that signature, because
an earlier sample hit would block the farther current recipient. -/
namespace DequeTraversal.Trace
open DequeMatrix DequeTraversalCorner
open Classical
noncomputable section
variable {n : Nat} {A : Trace n} {d : Bool}

private def hasEarlier (E : List (A.SpatialEntry d)) (S : List Nat) (e : A.SpatialEntry d) : Prop :=
  ∃p∈E,p.row<e.row ∧ p.key=e.key ∧ p.sig S=e.sig S

private theorem only_max_repeats {E : List (A.SpatialEntry d)} {S : List Nat} {e g : A.SpatialEntry d}
    (inS : ∀p∈E,A.src p.near∈S) (old : hasEarlier E S e)
    (same : e.row=g.row) (group : e.sig S=g.sig S)
    (less : rayRank d e.key<rayRank d g.key) : False := by
  obtain ⟨p,pm,pre,pk,ps⟩:=old
  have eq:=SpatialEntry.row_eq same
  have weak:=SpatialEntry.row_lt.mp pre
  have y:=e.toward
  have past := A.ray_source_chronology (d:=d) p.mark.1.1 weak (pk ▸ y)
  have guard := A.signature_cut (ps.trans group) (p.sig_mem (inS p pm))
  have h : A.Hit p.near e.key:=pk ▸ p.mark.1.1
  rw [eq] at y past
  obtain ⟨v,lt,vt,opp⟩:=A.intervening_opposite past h g.mark.1 y less
  exact g.mark.2.2.2 v (by omega) vt opp

private def actualChange (e : A.SpatialEntry d) : Nat := Classical.choose (A.run_first_switch e.mark)

private theorem actualChange_spec (e : A.SpatialEntry d) :
     A.Previous e.far (actualChange e) e.key ∧ actualChange e∈A.switchInto d e.key := by
  obtain ⟨_,pr,side,chg⟩:=Classical.choose_spec (A.run_first_switch e.mark)
  exact ⟨pr,A.switchInto_mem.mpr ⟨chg,side⟩⟩

def usedPairs (m : Matrix) (r c : Nat) : List (Nat×Nat) :=
  (List.range r).flatMap (fun i=>((List.range c).filter (m i)).map (fun j=>(i,j)))

theorem usedPairs_length (m : Matrix) (r c : Nat) : (usedPairs m r c).length=mass m r c := by
  simp only [usedPairs,List.length_flatMap,List.length_map]
  unfold mass
  rw [←range_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [DequeOscFinite.count_filter]
  exact range_sum c (fun j=>if m i j then 1 else 0)

private def charges (E : List (A.SpatialEntry d)) (S : List Nat) (e : A.SpatialEntry d) :
    Sum (Nat×Nat) (Nat×Nat) :=
  if hasEarlier E S e then .inl (macroPair E S e) else .inr (e.key,actualChange e)

private theorem charge_unique {E : List (A.SpatialEntry d)} {S : List Nat}
    (inS : ∀e∈E,A.src e.near∈S) {e g : A.SpatialEntry d} (eh:e∈E) (gh:g∈E)
    (eq : charges E S e=charges E S g) : e=g := by
  by_cases earlier : hasEarlier E S e <;> by_cases other : hasEarlier E S g
  · have pair := Sum.inl.inj (by simpa [charges,earlier,other] using eq :
      (Sum.inl (macroPair E S e) : Sum (Nat×Nat) (Nat×Nat))=.inl (macroPair E S g))
    obtain ⟨row,sig⟩:=macro_same eh gh pair
    apply SpatialEntry.equal_site (SpatialEntry.row_eq row)
    by_cases lt : rayRank d e.key<rayRank d g.key
    · exact False.elim (only_max_repeats inS earlier row sig lt)
    · by_cases gt : rayRank d g.key<rayRank d e.key
      · exact False.elim (only_max_repeats inS other row.symm sig.symm gt)
      · cases d <;> simp [rayRank] at lt gt <;> omega
  · simp [charges,earlier,other] at eq
  · simp [charges,earlier,other] at eq
  · have pair : e.key=g.key ∧ actualChange e=actualChange g := by simpa [charges,earlier,other] using eq
    have ep:=(actualChange_spec e).1
    have gp:=(actualChange_spec g).1
    rw [pair.1,pair.2] at ep
    have far:=A.previous_unique ep gp
    have sig : e.sig S=g.sig S := by simp [SpatialEntry.sig,far]
    rcases Nat.lt_trichotomy e.row g.row with eg|same|ge
    · exact False.elim (other ⟨e,eh,eg,pair.1,sig⟩)
    · exact SpatialEntry.equal_site (SpatialEntry.row_eq same) pair.1
    · exact False.elim (earlier ⟨g,gh,ge,pair.1.symm,sig.symm⟩)

def changeBudget (A : Trace n) (d : Bool) (D : List Nat) := (D.map (fun y=>(A.switchInto d y).length)).sum

/-- Exact sparse-target expansion. All genuine far generations are
charged to actual direction changes on the specified keys. -/
theorem genuine_target_tariff {E : List (A.SpatialEntry d)} {S D : List Nat} {K : Nat}
    (nd : E.Nodup) (inS : ∀e∈E,A.src e.near∈S) (inD : ∀e∈E,e.key∈D)
    (light : ∀e∈E,(A.switchInto d e.key).length≤K) :
    E.length≤rectangleCoefficient*((K+1)*(2*S.length))+A.changeBudget d D := by
  let m:=macroMatrix E S
  let rows:=(sourceHeaders E).length
  let cols:=(farHeaders E S).length
  let bank:=D.flatMap (fun y=>(A.switchInto d y).map (fun t=>(y,t)))
  let inv:=(usedPairs m rows cols).map Sum.inl++bank.map Sum.inr
  have unique : (E.map (charges E S)).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun ha hb ne eq=>ne (charge_unique inS ha hb eq)))
  have sub : E.map (charges E S)⊆inv := by
    intro i hi
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hi
    by_cases old : hasEarlier E S e
    · rw [charges,ite_eq_left old];apply List.mem_append_left
      apply List.mem_map_of_mem
      have bounds:=macro_in_range (S:=S) he
      apply List.mem_flatMap.mpr
      refine ⟨(macroPair E S e).1,List.mem_range.mpr bounds.1,List.mem_map.mpr ⟨(macroPair E S e).2,?_,rfl⟩⟩
      exact List.mem_filter.mpr ⟨List.mem_range.mpr bounds.2,decide_eq_true ⟨e,he,rfl⟩⟩
    · rw [charges,ite_eq_right old];apply List.mem_append_right
      apply List.mem_map_of_mem;apply List.mem_flatMap.mpr
      exact ⟨e.key,inD e he,List.mem_map.mpr ⟨_,(actualChange_spec e).2,rfl⟩⟩
  have cnt:=unique.length_le_of_subset sub
  have len : bank.length=A.changeBudget d D := by simp [bank,changeBudget,List.length_flatMap]
  have base:=macro_budget inS light
  simp only [inv,List.length_append,List.length_map,usedPairs_length,len] at cnt
  dsimp [m,rows,cols] at cnt
  omega


private def initialPayment (A : Trace n) (p : Nat×Nat) : Sum Nat Nat :=
  if ∃u,u<p.1 ∧ A.Hit u p.2 then .inl (A.src p.1) else .inr p.2

theorem sampled_initial_tariff {L : List (Nat×Nat)} {S D : List Nat} (nd : L.Nodup)
    (sites : ∀p∈L,A.InitMarked d p) (inS : ∀p∈L,A.src p.1∈S) (inD : ∀p∈L,p.2∈D) :
    L.length≤S.length+D.length := by
  have inject {p q : Nat×Nat} (hp : p∈L) (hq : q∈L) (same : initialPayment A p=initialPayment A q) :
      p=q := by
    apply A.initial_ticket_inj (sites p hp) (sites q hq)
    by_cases a : ∃u,u<p.1 ∧ A.Hit u p.2 <;> by_cases b : ∃u,u<q.1 ∧ A.Hit u q.2
    · have eq : A.src p.1=A.src q.1 := by simpa [initialPayment,a,b] using same
      have t:=A.src_inj _ _ (A.hit_time (sites p hp).1.1) (A.hit_time (sites q hq).1.1) eq
      simpa [initialTicket,a,b] using t
    · simp [initialPayment,a,b] at same
    · simp [initialPayment,a,b] at same
    · have eq : p.2=q.2 := by simpa [initialPayment,a,b] using same
      simp only [initialTicket,ite_eq_right a,ite_eq_right b];omega
  have nm : (L.map (initialPayment A)).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun ha hb ne same=>ne (inject ha hb same)))
  have sub : L.map (initialPayment A)⊆S.map Sum.inl++D.map Sum.inr := by
    intro v hv
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hv
    by_cases seen : ∃u,u<p.1 ∧ A.Hit u p.2
    · rw [initialPayment,ite_eq_left seen]
      exact List.mem_append_left _ (List.mem_map_of_mem (inS p hp))
    · rw [initialPayment,ite_eq_right seen]
      exact List.mem_append_right _ (List.mem_map_of_mem (inD p hp))
  simpa using nm.length_le_of_subset sub

private theorem materialize {L : List (Nat×Nat)} (nd : L.Nodup) (sites : ∀p∈L,A.Genuinely d p) :
    ∃E : List (A.SpatialEntry d), E.Nodup ∧ E.length=L.length ∧ ∀e∈E,(e.near,e.key)∈L := by
  let lift (p : {x//x∈L}) : A.SpatialEntry d :=
    ⟨p.val.1,p.val.2,(A.lastOpp d p.val.1 p.val.2).getD 0,by
      apply A.computed_run.mpr
      have valid:=sites p.val p.property
      refine ⟨valid.1,?_⟩
      have yes:=valid.2
      cases h:A.lastOpp d p.val.1 p.val.2 <;> simp [h] at *⟩
  let E:=L.attach.map lift
  have back : E.map (fun e=>(e.near,e.key))=L := by
    dsimp only [E];rw [List.map_map]
    exact List.attach_map_subtype_val L
  have different : (E.map (fun e=>(e.near,e.key))).Nodup:=back ▸ nd
  have distinct : E.Nodup := by
    apply (List.pairwise_map.mp different).imp
    intro a b ne same;subst b;exact ne rfl
  refine ⟨E,distinct,?_,?_⟩
  · simp [E]
  · intro e he
    rw [←back];exact List.mem_map_of_mem he

/-- Any arbitrary subcollection of distinct raw directional sites is
covered. Here S contains physical pivot ranks and D contains recipient
ranks; the switch budget is restricted to that same set of recipients. -/
theorem selected_target_tariff {raw : List (Nat×Nat)} {S D : List Nat} {K : Nat}
    (nd : raw.Nodup) (ray : ∀p∈raw,A.RayHit d p.1 p.2)
    (inS : ∀p∈raw,A.src p.1∈S) (inD : ∀p∈raw,p.2∈D)
    (light : ∀p∈raw,(A.switchInto d p.2).length≤K) :
    raw.length≤rectangleCoefficient*((K+1)*(2*S.length))+S.length+D.length+A.changeBudget d D := by
  let G:=raw.filter (fun p=>(A.lastOpp d p.1 p.2).isSome)
  let I:=raw.filter (fun p=>(A.lastOpp d p.1 p.2).isNone)
  have initial (p) (h : p∈I) : A.InitMarked d p := by
    obtain ⟨hp,other⟩:=List.mem_filter.mp h
    exact ⟨ray p hp,Option.isNone_iff_eq_none.mp other⟩
  have initPay:=sampled_initial_tariff (S:=S) (D:=D) (nd.filter _) initial
    (fun p h=>inS p (List.mem_filter.mp h).1) (fun p h=>inD p (List.mem_filter.mp h).1)
  have genuine (p) (h : p∈G) : A.Genuinely d p := by
    obtain ⟨hp,other⟩:=List.mem_filter.mp h
    exact ⟨ray p hp,other⟩
  obtain ⟨E,unique,dim,back⟩:=materialize (nd.filter _) genuine
  have rawMem (e : A.SpatialEntry d) (h : e∈E) : (e.near,e.key)∈raw :=
    (List.mem_filter.mp (back e h)).1
  have realPay:=genuine_target_tariff (S:=S) (D:=D) (K:=K) unique
    (fun e h=>inS _ (rawMem e h)) (fun e h=>inD _ (rawMem e h)) (fun e h=>light _ (rawMem e h))
  have cap : raw⊆I++G := by
    intro z hz
    cases h:A.lastOpp d z.1 z.2 with
    | none => exact List.mem_append_left _ (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
    | some u => exact List.mem_append_right _ (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
  have count:=nd.length_le_of_subset cap
  simp only [List.length_append] at count
  have fpay : G.length≤rectangleCoefficient*((K+1)*(2*S.length))+A.changeBudget d D := dim ▸ realPay
  change I.length≤S.length+D.length at initPay
  omega

/-- A canonical collection computed directly from the ordinary row-by-rank
record scans, including initial-generation sites. -/
def sampledRaySites (A : Trace n) (d : Bool) (S D : List Nat) : List (Nat×Nat) :=
    (A.rayCells d (List.range n)).filter (fun p=>decide (A.src p.1∈S ∧ p.2∈D))

theorem sampled_ray_tariff (A : Trace n) (d : Bool) (S D : List Nat) (K : Nat)
    (light : ∀y∈D,(A.switchInto d y).length≤K) :
    (A.sampledRaySites d S D).length≤rectangleCoefficient*((K+1)*(2*S.length))+
        S.length+D.length+A.changeBudget d D := by
  have facts (p) (h:p∈A.sampledRaySites d S D) : A.RayHit d p.1 p.2 ∧ A.src p.1∈S ∧ p.2∈D := by
    obtain ⟨hp,body⟩:=List.mem_filter.mp h
    exact ⟨of_decide_eq_true (List.mem_filter.mp hp).2,of_decide_eq_true body⟩
  exact selected_target_tariff (((A.cellsOn_nodup List.nodup_range).filter _).filter _)
    (fun p h=>(facts p h).1) (fun p h=>(facts p h).2.1) (fun p h=>(facts p h).2.2)
    (fun p h=>light _ (facts p h).2.2)

end
end DequeTraversal.Trace
