import Geometry.RawSlab
import Geometry.RunTable

/-! Slab counting with an independently chosen donor date at each end of
a historical chord. A near row is either the key's own death or its first
surviving neighbour's death. The receipt remembers one bit per charged
point in order to distinguish these two physical origins. -/
namespace DequeRunSlab
open DequeRawSlab DequeOscillator DequeOscFinite DequeOscMatrix DequeMatrix

structure Observed {cal : Calendar} (G : Geometry cal) (s : Site) where
  left : Entry cal
  right : Entry cal
  keyP : left.key=s.z
  keyC : right.key=s.z
  rowP : left.row=cal.death s.p ∨ left.row=G.parentRow s.p
  rowC : right.row=cal.death s.c ∨ right.row=G.parentRow s.c
  common : left.date=right.date
  oldCohit : Nat
  oldEdge : G.cohit oldCohit s.p s.c
  earlier : oldCohit<left.date
  livesP : cal.birth s.p<left.date ∧ left.date<cal.death s.p
  livesC : cal.birth s.c<left.date ∧ left.date<cal.death s.c

structure Input {cal : Calendar} (G : Geometry cal) (K : Nat) where
  high : List Nat
  highValid : ∀x∈high,G.key x
  sites : List Site
  distinct : sites.Nodup
  dates : Nat→List Nat
  coversFar : ∀x t,cal.far x t→t∈dates x
  leftHigh : ∀s∈sites,s.p∈high
  rightHigh : ∀s∈sites,s.c∈high
  ordered : ∀s∈sites,cal.death s.p<cal.death s.c
  low : ∀s∈sites,(dates s.z).length≤K
  rowUnique : ∀s∈sites,∀t∈sites,s.p=t.p→s.c=t.c→s=t
  colUnique : ∀s∈sites,∀t∈sites,s.c=t.c→s.z=t.z→s=t
  observed : ∀s∈sites,cal.death s.z≠G.parentRow s.c→Nonempty (Observed G s)

namespace Input
variable {cal : Calendar} {G : Geometry cal} {K : Nat}
def cuts (I : Input G K) := I.high.map cal.birth ++ I.high.map cal.death
def rows (I : Input G K) := I.high.map cal.death ++ I.high.map G.parentRow
def genuine (I : Input G K) := I.sites.filter (fun s=>decide (cal.death s.z≠G.parentRow s.c))
def exceptions (I : Input G K) := I.sites.filter (fun s=>decide (cal.death s.z=G.parentRow s.c))

private theorem member {I : Input G K} {s : Site} (h : s∈I.genuine) : s∈I.sites := (List.mem_filter.mp h).1
private theorem proper {I : Input G K} {s : Site} (h : s∈I.genuine) : cal.death s.z≠G.parentRow s.c := by
  have := (List.mem_filter.mp h).2; simpa using this

noncomputable def receipt (I : Input G K) (s : Site) (h : s∈I.genuine) : Observed G s :=
  Classical.choice (I.observed s (member h) (proper h))

noncomputable def date (I : Input G K) (s : Site) := by
  classical
  exact if h : s∈I.genuine then (I.receipt s h).left.date else 0

private theorem date_eq {I : Input G K} {s : Site} (h : s∈I.genuine) :
    I.date s=(I.receipt s h).left.date := by simp [date,h]

noncomputable def piece (I : Input G K) (s : Site) := rankBefore I.cuts (I.date s)

private def endpoint (s : Site) (x : Nat) := x=s.p ∨ x=s.c

private theorem high_endpoint {I : Input G K} {s : Site} (h : s∈I.genuine) {x : Nat} (v : endpoint s x) : x∈I.high := by
  rcases v with rfl|rfl
  · exact I.leftHigh s (member h)
  · exact I.rightHigh s (member h)

private theorem live {I : Input G K} {s : Site} (h : s∈I.genuine) {x : Nat} (v : endpoint s x) :
    cal.birth x<I.date s ∧ I.date s<cal.death x := by
  rw [date_eq h]
  rcases v with rfl|rfl
  · exact (I.receipt s h).livesP
  · exact (I.receipt s h).livesC

private theorem open_date {I : Input G K} {s : Site} (h : s∈I.genuine) : I.date s∉I.cuts := by
  rw [date_eq h]; let r:=I.receipt s h
  intro mem; rcases List.mem_append.mp mem with a|a
  · obtain ⟨y,hy,eq⟩ := List.mem_map.mp a; exact G.farOffBirth (I.highValid y hy) r.left.farMark eq.symm
  · obtain ⟨y,hy,eq⟩ := List.mem_map.mp a; exact G.farOffDeath (I.highValid y hy) r.left.farMark eq.symm

private theorem exchange_live {I : Input G K} {s t : Site} (hs : s∈I.genuine) (ht : t∈I.genuine)
    (eq : I.piece s=I.piece t) {x : Nat} (v : endpoint s x) :
    cal.birth x<I.date t ∧ I.date t<cal.death x := by
  have high:=high_endpoint hs v
  exact same_slab_live (List.mem_append_left _ (List.mem_map_of_mem high))
    (List.mem_append_right _ (List.mem_map_of_mem high)) (open_date ht) eq (live hs v)

/-- Two opposite proper chords in the same FAR slab cannot interlace. -/
theorem noncrossing {I : Input G K} {s t : Site} (hs : s∈I.genuine) (ht : t∈I.genuine)
    (ej : I.piece s=I.piece t) (a : cal.death s.p<cal.death t.p)
    (b : cal.death t.p<cal.death s.c) (c : cal.death s.c<cal.death t.c) : False := by
  have late:=G.crossing (I.receipt s hs).oldEdge (I.receipt t ht).oldEdge a b c
  have created:=(I.receipt t ht).earlier
  have ex:=(exchange_live hs ht ej (Or.inl rfl)).2
  rw [date_eq ht] at ex; omega

private def longer (I : Input G K) (s : Site) : Prop :=
  ∃ t∈I.genuine,I.piece s=I.piece t ∧ s.p=t.p ∧ cal.death s.c<cal.death t.c


noncomputable def rowDate (I : Input G K) (s : Site) (x : Nat) := by
  classical
  exact if hs:s∈I.genuine then if x=s.p then (I.receipt s hs).left.row
    else (I.receipt s hs).right.row else 0

noncomputable def coord (I : Input G K) (s : Site) (x : Nat) : Bool×(Nat×Nat) :=
  (decide (I.rowDate s x=cal.death x),(rankBefore I.rows (I.rowDate s x),I.piece s))

private theorem different {I : Input G K} {s : Site} (hs : s∈I.genuine) : s.p≠s.c := by
  intro eq; have h:=I.ordered s (member hs); rw [eq] at h; omega

private theorem row_choice {I : Input G K} {s : Site} (hs : s∈I.genuine) {x : Nat} (vx : endpoint s x) :
    I.rowDate s x=cal.death x ∨ I.rowDate s x=G.parentRow x := by
  rcases vx with rfl|rfl
  · simpa [rowDate,hs] using (I.receipt s hs).rowP
  · simpa [rowDate,hs,Ne.symm (different hs)] using (I.receipt s hs).rowC

private theorem row_mem {I : Input G K} {s : Site} (hs : s∈I.genuine) {x : Nat} (vx : endpoint s x) :
    I.rowDate s x∈I.rows := by
  have hx:=high_endpoint hs vx
  rcases row_choice hs vx with ed|er
  · exact ed ▸ List.mem_append_left _ (List.mem_map_of_mem hx)
  · exact er ▸ List.mem_append_right _ (List.mem_map_of_mem hx)

private theorem identifies {I : Input G K} {s t : Site} (hs : s∈I.genuine) (ht : t∈I.genuine)
    {x y : Nat} (vx : endpoint s x) (vy : endpoint t y)
    (eq : I.coord s x=I.coord t y) : x=y := by
  have md:=congrArg Prod.fst eq
  have jr:=congrArg (fun x=>x.2.1) eq
  have seg:=congrArg (fun x=>x.2.2) eq
  have ts : I.rowDate s x=I.rowDate t y := rank_inj_on (row_mem hs vx) (row_mem ht vy) jr
  change decide (I.rowDate s x=cal.death x)=decide (I.rowDate t y=cal.death y) at md
  have same : I.rowDate s x=cal.death x ↔ I.rowDate t y=cal.death y := by
    by_cases a:I.rowDate s x=cal.death x <;> by_cases b:I.rowDate t y=cal.death y <;> simp_all
  rcases row_choice hs vx with id|par
  · exact cal.deathUnique (id.symm.trans (ts.trans (same.mp id)))
  · by_cases h:I.rowDate t y=cal.death y
    · exact cal.deathUnique ((same.mpr h).symm.trans (ts.trans h))
    · have p2:=(row_choice ht vy).resolve_left h
      have ex:=exchange_live hs ht seg vx; have ey:=live ht vy
      exact G.liveSiblings (I.highValid _ (high_endpoint hs vx)) (I.highValid _ (high_endpoint ht vy))
        ex.1 ex.2 ey.1 ey.2 (par.symm.trans (ts.trans p2))

/-- An outerplane chord with a longer chord from the same source charges
its target. All remaining chords charge their source. Two nonlast chords
of distinct sources cannot charge the same target, by noncrossing. -/
noncomputable def charge (I : Input G K) (s : Site) : Sum (Bool×(Nat×Nat)) (Bool×(Nat×Nat)) := by
  classical
  exact if I.longer s then .inr (I.coord s s.c) else .inl (I.coord s s.p)

private theorem charge_inj {I : Input G K} {s t : Site} (hs : s∈I.genuine) (ht : t∈I.genuine)
    (eq : I.charge s=I.charge t) : s=t := by
  classical
  by_cases ls : I.longer s <;> by_cases lt : I.longer t
  · have same : I.coord s s.c=I.coord t t.c := by simpa [charge,ls,lt] using eq
    have cc:=identifies hs ht (Or.inr rfl) (Or.inr rfl) same
    have sj : I.piece s=I.piece t := congrArg (fun z=>z.2.2) same
    apply I.rowUnique s (member hs) t (member ht) _ cc
    apply cal.deathUnique
    rcases Nat.lt_trichotomy (cal.death s.p) (cal.death t.p) with pp|pp|pp
    · obtain ⟨w,hw,j,p,d⟩:=lt
      apply False.elim (I.noncrossing hs hw (sj.trans j) (p ▸ pp) _ (cc ▸ d))
      simpa [←p,cc] using I.ordered t (member ht)
    · exact pp
    · obtain ⟨w,hw,j,p,d⟩:=ls
      apply False.elim (I.noncrossing ht hw (sj.symm.trans j) (p ▸ pp) _ (cc ▸ d))
      simpa [←p,←cc] using I.ordered s (member hs)
  · simp [charge,ls,lt] at eq
  · simp [charge,ls,lt] at eq
  · have same : I.coord s s.p=I.coord t t.p := by simpa [charge,ls,lt] using eq
    have pp:=identifies hs ht (Or.inl rfl) (Or.inl rfl) same
    have j : I.piece s=I.piece t := congrArg (fun z=>z.2.2) same
    apply I.rowUnique s (member hs) t (member ht) pp (cal.deathUnique _)
    rcases Nat.lt_trichotomy (cal.death s.c) (cal.death t.c) with d|d|d
    · exact False.elim (ls ⟨t,ht,j,pp,d⟩)
    · exact d
    · exact False.elim (lt ⟨s,hs,j.symm,pp.symm,d⟩)


private theorem coord_hit {I : Input G K} {s : Site} (hs : s∈I.genuine) {x : Nat} (v : endpoint s x) :
    compact cal K I.rows I.cuts (I.coord s x).2.1 (I.coord s x).2.2 := by
  let r:=I.receipt s hs
  have low:=I.low s (member hs)
  have mem:=row_mem hs v
  rcases v with rfl|rfl
  · have fee:=activity_cap I.dates I.coversFar r.left; rw [r.keyP] at fee
    have atRow : I.rowDate s s.p=r.left.row := by simp [rowDate,hs,r]
    have cert:=compact_hit (cuts:=I.cuts) r.left (atRow ▸ mem) (Nat.le_trans fee low)
    simpa only [coord,piece,date_eq hs,atRow,r] using cert
  · have fee:=activity_cap I.dates I.coversFar r.right; rw [r.keyC] at fee
    have atRow : I.rowDate s s.c=r.right.row := by simp [rowDate,hs,r,Ne.symm (different hs)]
    have cert:=compact_hit (cuts:=I.cuts) r.right (atRow ▸ mem) (Nat.le_trans fee low)
    simpa only [coord,piece,date_eq hs,atRow,←r.common] using cert

private def side (I : Input G K) := 2*I.high.length+1

private theorem coord_mem {I : Input G K} {s : Site} (hs : s∈I.genuine) {x : Nat} (v : endpoint s x) :
    (I.coord s x).2 ∈ points (compact cal K I.rows I.cuts) I.side := by
  apply point_mem
  · have h:=rank_cap I.rows (I.rowDate s x)
    simp only [rows,List.length_append,List.length_map] at h
    change rankBefore _ _<2*I.high.length+1; unfold rows; omega
  · have h:=rank_cap I.cuts (I.date s)
    simp only [cuts,List.length_append,List.length_map] at h
    change rankBefore _ _<2*I.high.length+1; unfold cuts; omega
  · exact coord_hit hs v

private theorem exception_count (I : Input G K) : I.exceptions.length≤I.high.length := by
  apply DequePartial.inject_count _ _ Site.c (List.filter_sublist.nodup I.distinct)
  · intro s hs; exact I.rightHigh _ (List.mem_filter.mp hs).1
  · intro s hs t ht c
    obtain ⟨ms,ps⟩:=List.mem_filter.mp hs; obtain ⟨mt,pt⟩:=List.mem_filter.mp ht
    have ep : cal.death s.z=G.parentRow s.c := of_decide_eq_true ps
    have et : cal.death t.z=G.parentRow t.c := of_decide_eq_true pt
    exact I.colUnique s ms t mt c (cal.deathUnique (ep.trans ((congrArg G.parentRow c).trans et.symm)))


private theorem genuine_count (I : Input G K) :
    I.genuine.length≤4*mass (compact cal K I.rows I.cuts) I.side I.side := by
  classical
  let pts:=points (compact cal K I.rows I.cuts) I.side
  let tagged:=(pts.map (fun q=>(false,q))) ++ (pts.map (fun q=>(true,q)))
  let bag : List (Sum (Bool×(Nat×Nat)) (Bool×(Nat×Nat))) := tagged.map .inl ++ tagged.map .inr
  have mark {q : Bool×(Nat×Nat)} (inPts:q.2∈pts) : q∈tagged := by
    rcases q with ⟨flag,q⟩
    cases flag <;> simp [tagged,inPts]
  have incl (s : Site) (hs : s∈I.genuine) : I.charge s∈bag := by
    by_cases h:I.longer s
    · simp only [charge,h,↓reduceIte]; apply List.mem_append_right
      exact List.mem_map_of_mem (mark (coord_mem hs (Or.inr rfl)))
    · simp only [charge,h,↓reduceIte]; apply List.mem_append_left
      exact List.mem_map_of_mem (mark (coord_mem hs (Or.inl rfl)))
  have count:=DequePartial.inject_count _ bag I.charge (List.filter_sublist.nodup I.distinct) incl
    (fun _ hs _ ht eq=>charge_inj hs ht eq)
  simp only [bag,tagged,pts,List.length_append,List.length_map,points_length] at count
  unfold genuine
  omega

private theorem split_size (I : Input G K) : I.sites.length=I.exceptions.length+I.genuine.length := by
  unfold exceptions genuine
  generalize I.sites=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp at ih
    by_cases h : cal.death x.z=G.parentRow x.c <;> simp [List.filter,h] <;> omega

/-- Uniform low-witness estimate, including the potentially source-side
second receipt. The empty high set costs zero. -/
theorem sites_bound (I : Input G K) : I.sites.length≤(1+12*DequeRawSlab.Input.squareConstant)*((K+1)*I.high.length) := by
  have split:=I.split_size
  by_cases empty : I.high.length=0
  · have h : I.high=[] := List.length_eq_zero_iff.mp empty
    cases he : I.sites with
    | nil => simp
    | cons s ss => have m : s∈I.sites := he ▸ List.mem_cons_self
                   have bad:=I.leftHigh s m; simp [h] at bad
  · have sq : mass (compact cal K I.rows I.cuts) I.side I.side≤DequeRawSlab.Input.squareConstant*((K+1)*I.side) :=
      DequeOscFinite.square (K+1) (by omega) I.side _ (compact_avoids cal K I.rows I.cuts I.side)
    have hs : I.side≤3*I.high.length := by unfold side; omega
    have big:=Nat.mul_le_mul_left DequeRawSlab.Input.squareConstant (Nat.mul_le_mul_left (K+1) hs)
    have doubled:=Nat.mul_le_mul_left 4 (Nat.le_trans sq big)
    have bound:=Nat.le_trans I.genuine_count doubled
    have free : I.high.length≤(K+1)*I.high.length := by rw [Nat.add_mul]; simp
    calc I.sites.length = I.exceptions.length+I.genuine.length := split
         _≤ ((K+1)*I.high.length)+4*(DequeRawSlab.Input.squareConstant*((K+1)*(3*I.high.length))) :=
           Nat.add_le_add (Nat.le_trans I.exception_count free) bound
         _=(1+12*DequeRawSlab.Input.squareConstant)*((K+1)*I.high.length) := by
           rw [Nat.add_mul 1 (12*DequeRawSlab.Input.squareConstant) ((K+1)*I.high.length),Nat.one_mul]
           congr 1; rw [show 12=4*3 by decide]; ac_rfl

end Input
end DequeRunSlab
