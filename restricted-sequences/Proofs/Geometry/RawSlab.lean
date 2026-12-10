import Audits.OscillatorFinite
import Audits.FiniteTransport

/-! Low-target receipts on a raw physical elbow. A consecutive partition of
FAR dates and a monotone compression of parent rows are computed from the
chosen high keys.  No packing estimate for the charged sites is an input. -/
namespace DequeRawSlab
open DequeOscillator DequeOscMatrix DequeMatrix

/-- Number of chronological boundaries strictly before the date. Repeated
endpoints are allowed, including repeated parent rows. -/
def rankBefore : List Nat → Nat → Nat
  | [],_ => 0
  | x::xs,t => (if x<t then 1 else 0)+rankBefore xs t

theorem rank_cap (cuts : List Nat) (t : Nat) : rankBefore cuts t ≤ cuts.length := by
  induction cuts with
  | nil => exact Nat.le_refl _
  | cons x xs ih => by_cases h : x<t <;> simp [rankBefore,h] <;> omega

theorem rank_mono (cuts : List Nat) {a b : Nat} (h : a≤b) : rankBefore cuts a≤rankBefore cuts b := by
  induction cuts with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases p : x<a <;> by_cases q : x<b <;> simp [rankBefore,p,q] <;> try omega <;> omega

theorem rank_separates {cuts : List Nat} {x a b : Nat} (mem : x∈cuts) (ax : a≤x) (xb : x<b) :
    rankBefore cuts a<rankBefore cuts b := by
  induction cuts with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst y; have h := rank_mono ys (Nat.le_of_lt (Nat.lt_of_le_of_lt ax xb))
      have nx : ¬x<a := by omega
      simp [rankBefore,nx,xb]; omega
    · have h := ih tail
      by_cases p : y<a <;> by_cases q : y<b <;> simp [rankBefore,p,q] <;> try omega <;> omega

theorem rank_inj_on {cuts : List Nat} {a b : Nat} (ha : a∈cuts) (hb : b∈cuts)
    (eq : rankBefore cuts a=rankBefore cuts b) : a=b := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · have := rank_separates ha (Nat.le_refl a) h; omega
  · exact h
  · have := rank_separates hb (Nat.le_refl b) h; omega

/-- A lifetime whose endpoints are among the cuts stays alive on the whole
open piece. FAR marks are never at births or deaths on their receiving arm. -/
theorem same_slab_live {cuts : List Nat} {birth death a b : Nat}
    (hb : birth∈cuts) (hd : death∈cuts) (openB : b∉cuts)
    (eq : rankBefore cuts a=rankBefore cuts b) (live : birth<a ∧ a<death) :
    birth<b ∧ b<death := by
  constructor
  · apply Classical.byContradiction; intro hn
    have h := rank_separates hb (by omega : b≤birth) live.1
    omega
  · apply Classical.byContradiction; intro hn
    have ne : b≠death := fun h => openB (h ▸ hd)
    have h := rank_separates hd (by omega : a≤death) (by omega : death<b)
    omega

/-- A newer genuine FAR timestamp between two near cells would be an
intervening touch of the common target. -/
theorem same_last_far {cal : Calendar} (a b : Entry cal) (key : a.key=b.key)
    (earlier : a.row<b.row) (nonfar : ¬cal.far a.key a.row)
    (next : ∀ t, a.row<t → t<b.row → ¬cal.touch a.key t) : a.date=b.date := by
  have aToB := b.latest (key ▸ a.farMark) (Nat.lt_trans a.dateBefore earlier)
  have bFar : cal.far a.key b.date := key ▸ b.farMark
  have old : b.date<a.row := by
    rcases Nat.lt_trichotomy b.date a.row with h|h|h
    · exact h
    · exact False.elim (nonfar (h ▸ bFar))
    · exact False.elim (next b.date h b.dateBefore (cal.farTouch bFar))
  exact Nat.le_antisymm aToB (a.latest bFar old)

/-- All actual FAR dates of each key are covered; the calendar activity of
that key within any one near-source lifetime cannot exceed its whole list. -/
theorem activity_cap {cal : Calendar} (dates : Nat→List Nat)
    (cover : ∀x t, cal.far x t → t∈dates x) (e : Entry cal) :
    (activity cal e).length≤(dates e.key).length := by
  classical
  have nd : (activity cal e).Nodup := List.filter_sublist.nodup List.nodup_range
  apply nd.length_le_of_subset
  intro t ht
  exact cover _ _ (of_decide_eq_true (List.mem_filter.mp ht).2).2

/-- The OR matrix of physically certified calendar marks, indexed by the
chronological ranks of selected rows and of FAR-date slabs. -/
noncomputable def compact (cal : Calendar) (K : Nat) (rows cuts : List Nat) : Matrix :=
  fun i j => by
    classical
    exact decide (∃ e : Entry cal, e.row∈rows ∧ rankBefore rows e.row=i ∧
      rankBefore cuts e.date=j ∧ (activity cal e).length≤K)

theorem compact_hit {cal : Calendar} {K : Nat} {rows cuts : List Nat} (e : Entry cal)
    (member : e.row∈rows) (low : (activity cal e).length≤K) :
    compact cal K rows cuts (rankBefore rows e.row) (rankBefore cuts e.date) := by
  classical
  apply decide_eq_true; exact ⟨e,member,rfl,rfl,low⟩

theorem compact_avoids (cal : Calendar) (K : Nat) (rows cuts : List Nat) (n : Nat) :
    Avoids (K+1) (compact cal K rows cuts) n n := by
  classical
  let m:=compact cal K rows cuts
  let get (z : Mark m n n) := of_decide_eq_true z.hit
  let witness (z : Mark m n n) : Entry cal := Classical.choose (get z)
  have spec (z : Mark m n n) : (witness z).row ∈ rows ∧ rankBefore rows (witness z).row = z.row ∧
      rankBefore cuts (witness z).date = z.col ∧ (activity cal (witness z)).length ≤ K :=
    Classical.choose_spec (get z)
  have row (a b : Mark m n n) (h : a.row<b.row) : (witness a).row<(witness b).row := by
    apply Classical.byContradiction; intro rev; have mono := rank_mono rows (by omega : (witness b).row≤(witness a).row)
    have := (spec a).2.1; have := (spec b).2.1; omega
  have col (a b : Mark m n n) (h : a.col<b.col) : (witness a).date<(witness b).date := by
    apply Classical.byContradiction; intro rev; have mono := rank_mono cuts (by omega : (witness b).date≤(witness a).date)
    have := (spec a).2.2.1; have := (spec b).2.2.1; omega
  intro g count
  let real := g.transport witness row col
  exact relaxed_exclusion real.physical K (by simpa [real,Pattern.physical,Pattern.transport] using count)
    (spec g.center).2.2.2

/-- Literal list of occupied coordinates of a square matrix. -/
def points (m : Matrix) (n : Nat) : List (Nat×Nat) :=
  (List.range n).flatMap fun i => ((List.range n).filter (m i)).map fun j=>(i,j)

theorem point_mem {m : Matrix} {n i j : Nat} (hi : i<n) (hj : j<n) (hit : m i j) :
    (i,j)∈points m n := by
  apply List.mem_flatMap.mpr; refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,hit⟩,rfl⟩

private theorem row_length (m : Matrix) (i c : Nat) :
    ((List.range c).filter (m i)).length=rowSum m i c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [List.range_succ,List.filter_append,List.length_append]
    change ((List.range c).filter (m i)).length+([c].filter (m i)).length=
      rowSum m i c + (if m i c then 1 else 0)
    rw [ih]; cases h : m i c <;> simp [h]

theorem points_length (m : Matrix) (n : Nat) : (points m n).length=mass m n n := by
  have go (r : Nat) : ((List.range r).flatMap (fun i => ((List.range n).filter (m i)).map (fun j => (i,j)))).length=mass m r n := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih]
      simp [mass,sum,row_length]
  exact go n

/-- A physical site. The successor after z is used to obtain the observations,
so its identity need not be stored in the counting list. -/
structure Site where
  p : Nat
  c : Nat
  z : Nat
  deriving DecidableEq, Repr

/-- The geometry of previously created physical chords, stated in real
calendar dates. The crossing rule compares a creation date to a true death. -/
structure Geometry (cal : Calendar) where
  key : Nat→Prop
  parentRow : Nat→Nat
  cohit : Nat→Nat→Nat→Prop -- date, nearer endpoint, farther endpoint
  crossing : ∀ {u v a b c d}, cohit u a c → cohit v b d → cal.death a<cal.death b →
    cal.death b<cal.death c → cal.death c<cal.death d → cal.death a<v
  liveSiblings : ∀ {x y t}, key x → key y → cal.birth x<t → t<cal.death x → cal.birth y<t → t<cal.death y →
    parentRow x=parentRow y → x=y
  farOffBirth : ∀ {x y f}, key y → cal.far x f → f≠cal.birth y
  farOffDeath : ∀ {x y f}, key y → cal.far x f → f≠cal.death y

/-- Output of the literal row and sealing results for two consecutive
neighbors on a parent's release. The shared FAR date and its inclusion in
both high lifetimes are derived below, rather than supplied here. -/
structure Observations {cal : Calendar} (G : Geometry cal) (s : Site) where
  left : Entry cal
  right : Entry cal
  rowP : left.row=G.parentRow s.p
  rowC : right.row=G.parentRow s.c
  keyP : left.key=s.z
  keyC : right.key=s.z
  nextRow : left.row<right.row
  ownRow : ¬cal.far s.z left.row
  noIntervening : ∀t,left.row<t→t<right.row→¬cal.touch s.z t
  oldCohit : Nat
  laterCohit : Nat
  oldEdge : G.cohit oldCohit s.p s.c
  nearBirth : cal.birth s.p<oldCohit
  middleBirth : cal.birth s.c<oldCohit
  oldContact : cal.touch s.c oldCohit
  oldBefore : oldCohit<left.row
  oldAtDeath : left.row=cal.death s.c → oldCohit≤cal.before s.c left.row
  midLive : left.row≤cal.death s.c
  midNear : cal.death s.c<cal.death s.z
  cold : cal.before s.z left.row<laterCohit
  stillNear : laterCohit≤cal.death s.p

namespace Observations

theorem same_date {cal : Calendar} {G : Geometry cal} {s : Site} (x : Observations G s) :
    x.left.date=x.right.date :=
  same_last_far x.left x.right (x.keyP.trans x.keyC.symm) x.nextRow
    (x.keyP ▸ x.ownRow) (x.keyP ▸ x.noIntervening)

theorem between_cohits {cal : Calendar} {G : Geometry cal} {s : Site} (x : Observations G s) :
    x.oldCohit<x.left.date ∧ x.left.date<x.laterCohit := by
  have old : x.oldCohit≤cal.before s.c x.left.row := by
    rcases Nat.lt_or_eq_of_le x.midLive with alive | dies
    · exact cal.stampPersists x.oldContact x.oldBefore alive
    · exact x.oldAtDeath dies
  have cap := x.left.qualifies (Nat.lt_trans x.middleBirth x.oldBefore) x.midLive (x.keyP ▸ x.midNear)
  have cold := cal.stampPersists (cal.farTouch x.left.farMark) x.left.dateBefore x.left.targetSurvives
  rw [x.keyP] at cold
  exact ⟨by omega,by have := x.cold; omega⟩

end Observations

structure Input {cal : Calendar} (G : Geometry cal) (K : Nat) where
  high : List Nat
  highValid : ∀ x∈high, G.key x
  sites : List Site
  distinct : sites.Nodup
  dates : Nat→List Nat
  coversFar : ∀ x t, cal.far x t → t∈dates x
  leftHigh : ∀s∈sites,s.p∈high
  rightHigh : ∀s∈sites,s.c∈high
  ordered : ∀s∈sites,cal.death s.p<cal.death s.c
  low : ∀s∈sites,(dates s.z).length≤K
  rowUnique : ∀s∈sites,∀t∈sites,s.p=t.p→s.c=t.c→s=t
  colUnique : ∀s∈sites,∀t∈sites,s.c=t.c→s.z=t.z→s=t
  observed : ∀s∈sites,cal.death s.z≠G.parentRow s.c→Nonempty (Observations G s)

namespace Input
variable {cal : Calendar} {G : Geometry cal} {K : Nat}

def cuts (I : Input G K) := I.high.map cal.birth ++ I.high.map cal.death
def rows (I : Input G K) := I.high.map G.parentRow
def genuine (I : Input G K) := I.sites.filter (fun s=>decide (cal.death s.z≠G.parentRow s.c))
def exceptions (I : Input G K) := I.sites.filter (fun s=>decide (cal.death s.z=G.parentRow s.c))

private theorem member {I : Input G K} {s : Site} (h : s∈I.genuine) : s∈I.sites := (List.mem_filter.mp h).1
private theorem proper {I : Input G K} {s : Site} (h : s∈I.genuine) : cal.death s.z≠G.parentRow s.c := by
  have := (List.mem_filter.mp h).2; simpa using this

noncomputable def receipt (I : Input G K) (s : Site) (h : s∈I.genuine) : Observations G s :=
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
  rw [date_eq h]; let r:=I.receipt s h
  have info:=r.between_cohits
  change cal.birth x<r.left.date ∧ r.left.date<cal.death x
  rcases v with rfl|rfl
  · exact ⟨Nat.lt_trans r.nearBirth info.1,Nat.lt_of_lt_of_le info.2 r.stillNear⟩
  · exact ⟨Nat.lt_trans r.middleBirth info.1,Nat.lt_of_lt_of_le r.left.dateBefore r.midLive⟩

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

private theorem parent_identifies {I : Input G K} {s t : Site} (hs : s∈I.genuine) (ht : t∈I.genuine)
    (ej : I.piece s=I.piece t) {x y : Nat} (vx : endpoint s x) (vy : endpoint t y)
    (er : rankBefore I.rows (G.parentRow x)=rankBefore I.rows (G.parentRow y)) : x=y := by
  have ex:=exchange_live hs ht ej vx; have ey:=live ht vy
  apply G.liveSiblings (I.highValid _ (high_endpoint hs vx)) (I.highValid _ (high_endpoint ht vy)) ex.1 ex.2 ey.1 ey.2
  exact rank_inj_on (List.mem_map_of_mem (high_endpoint hs vx)) (List.mem_map_of_mem (high_endpoint ht vy)) er

/-- Two opposite proper chords in the same FAR slab cannot interlace. -/
theorem noncrossing {I : Input G K} {s t : Site} (hs : s∈I.genuine) (ht : t∈I.genuine)
    (ej : I.piece s=I.piece t) (a : cal.death s.p<cal.death t.p)
    (b : cal.death t.p<cal.death s.c) (c : cal.death s.c<cal.death t.c) : False := by
  have late:=G.crossing (I.receipt s hs).oldEdge (I.receipt t ht).oldEdge a b c
  have created:=(I.receipt t ht).between_cohits.1
  have ex:=(exchange_live hs ht ej (Or.inl rfl)).2
  rw [date_eq ht] at ex; omega

private def longer (I : Input G K) (s : Site) : Prop :=
  ∃ t∈I.genuine,I.piece s=I.piece t ∧ s.p=t.p ∧ cal.death s.c<cal.death t.c

noncomputable def coord (I : Input G K) (s : Site) (x : Nat) := (rankBefore I.rows (G.parentRow x), I.piece s)

/-- An outerplane chord with a longer chord from the same source charges
its target. All remaining chords charge their source. Two nonlast chords
of distinct sources cannot charge the same target, by noncrossing. -/
noncomputable def charge (I : Input G K) (s : Site) : Sum (Nat×Nat) (Nat×Nat) := by
  classical
  exact if I.longer s then .inr (I.coord s s.c) else .inl (I.coord s s.p)

private theorem left_of_coord {I : Input G K} {s t : Site} (hs : s∈I.genuine) (ht : t∈I.genuine)
    (eq : I.coord s s.p=I.coord t t.p) : s.p=t.p :=
  parent_identifies hs ht (congrArg Prod.snd eq) (Or.inl rfl) (Or.inl rfl) (congrArg Prod.fst eq)

private theorem right_of_coord {I : Input G K} {s t : Site} (hs : s∈I.genuine) (ht : t∈I.genuine)
    (eq : I.coord s s.c=I.coord t t.c) : s.c=t.c :=
  parent_identifies hs ht (congrArg Prod.snd eq) (Or.inr rfl) (Or.inr rfl) (congrArg Prod.fst eq)

private theorem charge_inj {I : Input G K} {s t : Site} (hs : s∈I.genuine) (ht : t∈I.genuine)
    (eq : I.charge s=I.charge t) : s=t := by
  classical
  by_cases ls : I.longer s <;> by_cases lt : I.longer t
  · have same : I.coord s s.c=I.coord t t.c := by simpa [charge,ls,lt] using eq
    have cc:=right_of_coord hs ht same
    have sj : I.piece s=I.piece t := congrArg Prod.snd same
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
    have pp:=left_of_coord hs ht same
    have j : I.piece s=I.piece t := congrArg Prod.snd same
    apply I.rowUnique s (member hs) t (member ht) pp (cal.deathUnique _)
    rcases Nat.lt_trichotomy (cal.death s.c) (cal.death t.c) with d|d|d
    · exact False.elim (ls ⟨t,ht,j,pp,d⟩)
    · exact d
    · exact False.elim (lt ⟨s,hs,j.symm,pp.symm,d⟩)

private theorem coord_hit {I : Input G K} {s : Site} (hs : s∈I.genuine) {x : Nat} (v : endpoint s x) :
    compact cal K I.rows I.cuts (I.coord s x).1 (I.coord s x).2 := by
  let r:=I.receipt s hs
  have high:=high_endpoint hs v
  have inRows : G.parentRow x∈I.rows := List.mem_map_of_mem high
  have low:=I.low s (member hs)
  rcases v with rfl|rfl
  · have fee:=activity_cap I.dates I.coversFar r.left
    rw [r.keyP] at fee
    have cert:=compact_hit (cuts:=I.cuts) r.left (r.rowP ▸ inRows) (Nat.le_trans fee low)
    simpa only [coord,piece,date_eq hs,←r.rowP] using cert
  · have fee:=activity_cap I.dates I.coversFar r.right
    rw [r.keyC] at fee
    have cert:=compact_hit (cuts:=I.cuts) r.right (r.rowC ▸ inRows) (Nat.le_trans fee low)
    simpa only [coord,piece,date_eq hs,←r.rowC,←r.same_date] using cert

private def side (I : Input G K) := 2*I.high.length+1

private theorem coord_mem {I : Input G K} {s : Site} (hs : s∈I.genuine) {x : Nat} (v : endpoint s x) :
    I.coord s x ∈ points (compact cal K I.rows I.cuts) I.side := by
  apply point_mem (i:=rankBefore I.rows (G.parentRow x)) (j:=I.piece s)
  · have h:=rank_cap I.rows (G.parentRow x); simp only [rows,List.length_map] at h
    unfold side rows; omega
  · have h:=rank_cap I.cuts (I.date s)
    simp only [cuts,List.length_append,List.length_map] at h
    unfold piece side cuts; omega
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
    I.genuine.length≤2*mass (compact cal K I.rows I.cuts) I.side I.side := by
  classical
  let pts:=points (compact cal K I.rows I.cuts) I.side
  let bag : List (Sum (Nat×Nat) (Nat×Nat)):=pts.map .inl ++ pts.map .inr
  have incl (s : Site) (hs : s∈I.genuine) : I.charge s∈bag := by
    by_cases h:I.longer s
    · simp only [charge,h,↓reduceIte]; apply List.mem_append_right
      exact List.mem_map_of_mem (coord_mem hs (Or.inr rfl))
    · simp only [charge,h,↓reduceIte]; apply List.mem_append_left
      exact List.mem_map_of_mem (coord_mem hs (Or.inl rfl))
  have count:=DequePartial.inject_count _ bag I.charge (List.filter_sublist.nodup I.distinct) incl
    (fun _ hs _ ht eq=>charge_inj hs ht eq)
  simpa [bag,pts,genuine,List.length_append,points_length,Nat.two_mul] using count

private theorem split_size (I : Input G K) : I.sites.length=I.exceptions.length+I.genuine.length := by
  unfold exceptions genuine
  generalize I.sites=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp at ih
    by_cases h : cal.death x.z=G.parentRow x.c <;> simp [List.filter,h] <;> omega

/-- The absolute coefficient in the proved finite square oscillator estimate. -/
def squareConstant := 4*16384*(1+(2*16384+1)*16)

/-- Uniform low-witness estimate, including the potentially source-side
second receipt. The empty high set costs zero. -/
theorem sites_bound (I : Input G K) : I.sites.length≤(1+6*squareConstant)*((K+1)*I.high.length) := by
  have split:=I.split_size
  by_cases empty : I.high.length=0
  · have h : I.high=[] := List.length_eq_zero_iff.mp empty
    cases he : I.sites with
    | nil => simp
    | cons s ss => have m : s∈I.sites := he ▸ List.mem_cons_self
                   have bad:=I.leftHigh s m; simp [h] at bad
  · have sq : mass (compact cal K I.rows I.cuts) I.side I.side≤squareConstant*((K+1)*I.side) :=
      DequeOscFinite.square (K+1) (by omega) I.side _ (compact_avoids cal K I.rows I.cuts I.side)
    have hs : I.side≤3*I.high.length := by unfold side; omega
    have big:=Nat.mul_le_mul_left squareConstant (Nat.mul_le_mul_left (K+1) hs)
    have doubled:=Nat.mul_le_mul_left 2 (Nat.le_trans sq big)
    have bound:=Nat.le_trans I.genuine_count doubled
    have free : I.high.length≤(K+1)*I.high.length := by rw [Nat.add_mul]; simp
    calc I.sites.length = I.exceptions.length+I.genuine.length := split
         _≤ ((K+1)*I.high.length)+2*(squareConstant*((K+1)*(3*I.high.length))) :=
           Nat.add_le_add (Nat.le_trans I.exception_count free) bound
         _=(1+6*squareConstant)*((K+1)*I.high.length) := by
           rw [Nat.add_mul 1 (6*squareConstant) ((K+1)*I.high.length),Nat.one_mul]
           congr 1; rw [show 6=2*3 by decide]; ac_rfl

end Input
end DequeRawSlab
