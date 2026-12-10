import Geometry.TraversalRunAlphabet
import Geometry.TraversalForkRows

/-! The external Davenport--Schinzel input is isolated as a theorem about
finite ordered zero-one matrices. The supports, images and charges here
are built from the actual generalized split execution. -/
namespace DequeTraversal.OrderedMatrix

abbrev Cell := Int×Int

/-- The two-symbol four-column alternating pattern. -/
def AvoidFour (es : List Cell) : Prop :=
  ∀ x y a b c d : Int, x<y → a<b → b<c → c<d →
    (y,a)∈es → (x,b)∈es → (y,c)∈es → (x,d)∈es → False

/-- The two-symbol five-column alternating pattern. -/
def AvoidFive (es : List Cell) : Prop :=
  ∀ x y a b c d e : Int, x<y → a<b → b<c → c<d → d<e →
    (y,a)∈es → (x,b)∈es → (y,c)∈es → (x,d)∈es → (y,e)∈es → False

/-- Counting ordered coordinates by the size of their declared finite
supports is invariant under order-preserving relabeling. Labels in an
unused part of the supplied supports need not appear in the matrix. -/
def Bound (avoids : List Cell → Prop) (B : Nat→Nat→Nat) : Prop :=
  ∀ rows cols : List Int, ∀ es : List Cell, es.Nodup →
  (∀p,p∈es→p.1∈rows ∧ p.2∈cols) → avoids es →
  es.length ≤ B rows.length cols.length

end DequeTraversal.OrderedMatrix
namespace DequeTraversal.Trace
open Classical OrderedMatrix
noncomputable section
variable {n : Nat} (A : Trace n)

def cellsOn (ds : List Nat) : List (Nat×Nat) :=
  ds.flatMap fun t=>(A.touchedRanks t).map fun y=>(t,y)

theorem cellsOn_length (ds : List Nat) : (A.cellsOn ds).length=A.degreeOfDates ds := by
  simp [cellsOn,degreeOfDates,List.length_flatMap]

theorem cellsOn_mem {ds : List Nat} {t y : Nat} :
    (t,y)∈A.cellsOn ds ↔ t∈ds ∧ A.Hit t y := by
  simp [cellsOn,A.touchedRanks_mem]

theorem cellsOn_nodup {ds : List Nat} (nd : ds.Nodup) : (A.cellsOn ds).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro t _
    apply List.pairwise_map.mpr
    exact (List.nodup_range.filter _).imp (fun {a b} ne eq=>ne (Prod.mk.inj eq).2)
  · apply List.Pairwise.imp _ nd
    intro t u ht p hp q hq same
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp hp
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hq
    exact ht (Prod.mk.inj same).1

private theorem rank_inj {d : Bool} {x y : Nat} (eq : rayRank d x=rayRank d y) : x=y := by
  cases d <;> simp [rayRank] at eq <;> omega

def symbolCode (d : Bool) (g : Nat×Nat) : Int :=
  rayRank d g.1*((n:Int)+1)+(g.2:Int)

private theorem code_key_lt {d : Bool} {g k : Nat×Nat} (hg : g.2<n)
    (lt : rayRank d g.1<rayRank d k.1) : symbolCode (n:=n) d g<symbolCode (n:=n) d k := by
  have sep := Int.mul_le_mul_of_nonneg_right
    (show rayRank d g.1+1≤rayRank d k.1 by omega) (show 0≤(n:Int)+1 by omega)
  simp only [Int.add_mul,Int.one_mul] at sep
  unfold symbolCode; omega

private theorem code_order {d : Bool} {g k : Nat×Nat} (hk : k.2<n)
    (lt : symbolCode (n:=n) d g<symbolCode (n:=n) d k) : symbolBefore d g k := by
  by_cases forward : rayRank d g.1<rayRank d k.1
  · exact Or.inl forward
  · by_cases back : rayRank d k.1<rayRank d g.1
    · have := code_key_lt hk back; omega
    · have eq : rayRank d g.1=rayRank d k.1 := by omega
      exact Or.inr ⟨rank_inj eq,by unfold symbolCode at lt; rw [eq] at lt; omega⟩

private theorem code_inj {d : Bool} {g k : Nat×Nat} (hg : g.2<n) (hk : k.2<n)
    (same : symbolCode (n:=n) d g=symbolCode (n:=n) d k) : g=k := by
  have eq : rayRank d g.1=rayRank d k.1 := by
    by_cases lt : rayRank d g.1<rayRank d k.1
    · have := code_key_lt hg lt; omega
    · by_cases gt : rayRank d k.1<rayRank d g.1
      · have := code_key_lt hk gt; omega
      · omega
  exact Prod.ext (rank_inj eq) (by unfold symbolCode at same; rw [eq] at same; omega)

def runLabel (d : Bool) (p : Nat×Nat) : Nat×Nat :=
  (p.2,(A.lastOpp d p.1 p.2).getD 0)

def Genuinely (d : Bool) (p : Nat×Nat) : Prop :=
  A.RayHit d p.1 p.2 ∧ (A.lastOpp d p.1 p.2).isSome

def genCells (d : Bool) (ds : List Nat) :=
  (A.cellsOn ds).filter fun p=>decide (A.Genuinely d p)

def initCells (d : Bool) (ds : List Nat) :=
  (A.cellsOn ds).filter fun p=>decide (A.InitMarked d p)

def rayCells (d : Bool) (ds : List Nat) :=
  (A.cellsOn ds).filter fun p=>decide (A.RayHit d p.1 p.2)

private theorem genuinely_run {d : Bool} {p : Nat×Nat} (h : A.Genuinely d p) :
    A.RunMark d p.1 (A.runLabel d p).1 (A.runLabel d p).2 := by
  apply A.computed_run.mpr
  refine ⟨h.1,?_⟩
  have yes:=h.2
  cases q:A.lastOpp d p.1 p.2 <;> simp [runLabel,q] at *

private theorem gen_mem {d : Bool} {ds : List Nat} {p : Nat×Nat} (h : p∈A.genCells d ds) :
    p.1∈ds ∧ A.RunMark d p.1 (A.runLabel d p).1 (A.runLabel d p).2 := by
  have h':=List.mem_filter.mp h
  exact ⟨(A.cellsOn_mem.mp h'.1).1,A.genuinely_run (of_decide_eq_true h'.2)⟩

def fourCell (d : Bool) (p : Nat×Nat) : Cell :=
  (symbolCode (n:=n) d (A.runLabel d p),rayRank d (A.src p.1))

private theorem four_injective {d : Bool} {ds : List Nat} {p q : Nat×Nat}
    (hp : p∈A.genCells d ds) (hq : q∈A.genCells d ds)
    (eq : A.fourCell d p=A.fourCell d q) : p=q := by
  obtain ⟨_,mp⟩:=A.gen_mem hp; obtain ⟨_,mq⟩:=A.gen_mem hq
  have ge := code_inj (A.hit_time mp.2.2.1.1) (A.hit_time mq.2.2.1.1) (Prod.mk.inj eq).1
  exact Prod.ext (A.src_inj _ _ (A.hit_time mp.1.1) (A.hit_time mq.1.1) (rank_inj (Prod.mk.inj eq).2))
    (congrArg Prod.fst ge)

private theorem four_avoids (d : Bool) (ds : List Nat) :
    AvoidFour ((A.genCells d ds).map (A.fourCell d)) := by
  intro x y a b c e xy ab bc ce ya xb yc xe
  obtain ⟨pa,ha,sa⟩:=List.mem_map.mp ya; obtain ⟨pb,hb,sb⟩:=List.mem_map.mp xb
  obtain ⟨pc,hc,sc⟩:=List.mem_map.mp yc; obtain ⟨pe,he,se⟩:=List.mem_map.mp xe
  have ma:=(A.gen_mem ha).2; have mb:=(A.gen_mem hb).2
  have mc:=(A.gen_mem hc).2; have me:=(A.gen_mem he).2
  obtain ⟨ay,aa⟩:=Prod.mk.inj sa; obtain ⟨bx,bb⟩:=Prod.mk.inj sb
  obtain ⟨cy,cc⟩:=Prod.mk.inj sc; obtain ⟨ex,ee⟩:=Prod.mk.inj se
  have ac := code_inj (A.hit_time ma.2.2.1.1) (A.hit_time mc.2.2.1.1) (ay.trans cy.symm)
  have be := code_inj (A.hit_time mb.2.2.1.1) (A.hit_time me.2.2.1.1) (bx.trans ex.symm)
  rw [←ac] at mc
  rw [←be] at me
  exact A.no_four_symbols ma mb mc me (by omega) (by omega) (by omega)
    (code_order (A.hit_time ma.2.2.1.1) (by omega))

theorem genuine_via_four {d : Bool} {ds : List Nat} (nd : ds.Nodup)
    {B : Nat→Nat→Nat} (ext : Bound AvoidFour B) :
    (A.genCells d ds).length≤B A.switchSites.length ds.length := by
  let rows:=A.switchSites.map (fun p=>symbolCode (n:=n) d (A.runLabel d p))
  let cols:=ds.map (fun t=>rayRank d (A.src t))
  let es:=(A.genCells d ds).map (A.fourCell d)
  have distinct : es.Nodup := by
    apply List.pairwise_map.mpr
    exact ((A.cellsOn_nodup nd).filter _).imp_of_mem
      (fun hp hq diff same=>diff (A.four_injective hp hq same))
  have cap : ∀q,q∈es→q.1∈rows ∧ q.2∈cols := by
    intro q h
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    obtain ⟨date,m⟩:=A.gen_mem hp
    obtain ⟨u,_,prev,ray,chg⟩:=A.run_first_switch m
    have code : A.lastOpp d u p.2=some (A.runLabel d p).2 :=
      A.lastOpp_some.mpr ⟨prev.2.2.1,m.2.2.1,fun v fv vu op=>prev.2.2.2 v fv vu op.1⟩
    refine ⟨List.mem_map.mpr ⟨(u,p.2),(A.mem_switchSites _).mpr chg,?_⟩,
      List.mem_map.mpr ⟨p.1,date,rfl⟩⟩
    change symbolCode (n:=n) d (p.2,(A.lastOpp d u p.2).getD 0)=_
    rw [code]; rfl
  have upper:=ext rows cols es distinct cap (A.four_avoids d ds)
  simpa [es,rows,cols] using upper


def fiveCell (d : Bool) (p : Nat×Nat) : Cell := ((p.1:Int),rayRank d p.2)

private theorem five_mem {d : Bool} {ds : List Nat} {t y : Int}
    (h : (t,y)∈(A.rayCells d ds).map (fiveCell d)) :
    ∃ u z : Nat, u∈ds ∧ A.RayHit d u z ∧ (u:Int)=t ∧ rayRank d z=y := by
  obtain ⟨⟨u,z⟩,hm,eq⟩:=List.mem_map.mp h
  obtain ⟨hh,ray⟩:=List.mem_filter.mp hm
  obtain ⟨date,_⟩:=A.cellsOn_mem.mp hh
  exact ⟨u,z,date,of_decide_eq_true ray,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2⟩

private theorem five_avoids (d : Bool) (ds : List Nat) :
    AvoidFive ((A.rayCells d ds).map (fiveCell d)) := by
  intro x y a b c e f xy ab bc ce ef ya xb yc xe yf
  obtain ⟨ua,va,_,ma,ua',va'⟩:=A.five_mem ya
  obtain ⟨ub,vb,_,mb,ub',vb'⟩:=A.five_mem xb
  obtain ⟨uc,vc,_,mc,uc',vc'⟩:=A.five_mem yc
  obtain ⟨ue,ve,_,me,ue',ve'⟩:=A.five_mem xe
  obtain ⟨uf,vf,_,mf,uf',vf'⟩:=A.five_mem yf
  have ac : uc=ua := by omega
  have be : ue=ub := by omega
  have af : uf=ua := by omega
  subst uc; subst ue; subst uf
  exact A.sparse_no_five (by omega) ma mb.1 mc.1 me.1 mf (by omega) (by omega)
    (by omega) (by omega)

theorem ray_via_five {d : Bool} {ds : List Nat} (nd : ds.Nodup)
    {B : Nat→Nat→Nat} (ext : Bound AvoidFive B) :
    (A.rayCells d ds).length≤B ds.length n := by
  let es:=(A.rayCells d ds).map (fiveCell d)
  let rows:=ds.map (fun (t : Nat)=>(t:Int))
  let cols:=(List.range n).map (rayRank d)
  have distinct : es.Nodup := by
    apply List.pairwise_map.mpr
    refine ((A.cellsOn_nodup nd).filter _).imp ?_
    intro p q ne eq
    obtain ⟨first,second⟩:=Prod.mk.inj eq
    exact ne (Prod.ext (by omega) (rank_inj second))
  have cap : ∀q,q∈es→q.1∈rows ∧ q.2∈cols := by
    intro ⟨t,y⟩ h
    obtain ⟨u,z,ud,mark,coord₁,coord₂⟩:=A.five_mem h
    exact ⟨List.mem_map.mpr ⟨u,ud,coord₁⟩,
      List.mem_map.mpr ⟨z,List.mem_range.mpr (A.hit_live mark.1).1,coord₂⟩⟩
  have upper:=ext rows cols es distinct cap (A.five_avoids d ds)
  simpa [es,rows,cols] using upper

private theorem split_rays {ds : List Nat} (nd : ds.Nodup) :
    A.degreeOfDates ds≤ds.length+(A.rayCells false ds).length+(A.rayCells true ds).length := by
  let sources:=ds.map fun t=>(t,A.src t)
  have sub : A.cellsOn ds⊆sources++A.rayCells false ds++A.rayCells true ds := by
    intro ⟨t,y⟩ h
    obtain ⟨date,m⟩:=A.cellsOn_mem.mp h
    by_cases eq : A.src t=y
    · apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_map.mpr ⟨t,date,by simp [eq]⟩
    · by_cases lr : A.src t<y
      · apply List.mem_append_right
        apply List.mem_filter.mpr
        exact ⟨h,decide_eq_true (show A.RayHit true t y from ⟨m,by simpa [rayRank] using lr⟩)⟩
      · apply List.mem_append_left; apply List.mem_append_right
        apply List.mem_filter.mpr
        exact ⟨h,decide_eq_true (show A.RayHit false t y from ⟨m,by simp [rayRank];omega⟩)⟩
  have count:=(A.cellsOn_nodup nd).length_le_of_subset sub
  simpa [A.cellsOn_length,sources,Nat.add_assoc] using count

private theorem split_runs {d : Bool} {ds : List Nat} (nd : ds.Nodup) :
    (A.rayCells d ds).length≤2*n+(A.genCells d ds).length := by
  have sub : A.rayCells d ds⊆A.initCells d ds++A.genCells d ds := by
    intro p h
    obtain ⟨cell,h'⟩:=List.mem_filter.mp h
    have ray : A.RayHit d p.1 p.2:=of_decide_eq_true h'
    cases eq:A.lastOpp d p.1 p.2 with
    | none =>
      exact List.mem_append_left _ (List.mem_filter.mpr
        ⟨cell,decide_eq_true (show A.InitMarked d p from ⟨ray,eq⟩)⟩)
    | some f =>
      exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨cell,decide_eq_true (show A.Genuinely d p from ⟨ray,by simp [eq]⟩)⟩)
  have rnodup : (A.rayCells d ds).Nodup := (A.cellsOn_nodup nd).filter _
  have count:=rnodup.length_le_of_subset sub
  have init:=A.initial_sites_le (d:=d) (A.initCells d ds) ((A.cellsOn_nodup nd).filter _)
    (fun _ h=>of_decide_eq_true (List.mem_filter.mp h).2)
  simp only [List.length_append] at count
  omega

/-- Cost of any distinct set of genuine split rows, including their own source. -/
theorem selected_degree_via_five {ds : List Nat} (nd : ds.Nodup)
    {B : Nat→Nat→Nat} (ext : Bound AvoidFive B) :
    A.degreeOfDates ds≤ds.length+2*B ds.length n := by
  have all:=A.split_rays nd
  have left:=A.ray_via_five (d:=false) nd ext
  have right:=A.ray_via_five (d:=true) nd ext
  omega

/-- The first support dimension counts actual direction changes, over both rays. -/
theorem degree_via_generations {ds : List Nat} (nd : ds.Nodup)
    {B : Nat→Nat→Nat} (ext : Bound AvoidFour B) :
    A.degreeOfDates ds≤ds.length+4*n+2*B A.switchSites.length ds.length := by
  have all:=A.split_rays nd
  have left:=A.split_runs (d:=false) nd
  have right:=A.split_runs (d:=true) nd
  have lgen:=A.genuine_via_four (d:=false) nd ext
  have rgen:=A.genuine_via_four (d:=true) nd ext
  omega

/-- Actual direction runs represented among the selected paid cells.
The time coordinate identifies the literal last opposite-side stamp. -/
def representedRuns (d : Bool) (ds : List Nat) :=
  ((A.genCells d ds).map (A.runLabel d)).eraseDups

theorem selected_representation (d : Bool) {ds : List Nat} (nd : ds.Nodup)
    {B : Nat→Nat→Nat} (ext : Bound AvoidFour B) :
    (A.genCells d ds).length≤B (A.representedRuns d ds).length ds.length := by
  let rows := (A.representedRuns d ds).map (symbolCode (n:=n) d)
  let cols := ds.map (fun t=>rayRank d (A.src t))
  let es := (A.genCells d ds).map (A.fourCell d)
  have distinct : es.Nodup := by
    apply List.pairwise_map.mpr
    exact ((A.cellsOn_nodup nd).filter _).imp_of_mem
      (fun hp hq diff same=>diff (A.four_injective hp hq same))
  have support : ∀q,q∈es→q.1∈rows ∧ q.2∈cols := by
    intro q m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    have mr : A.runLabel d p∈A.representedRuns d ds := by
      unfold representedRuns
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p,mp,rfl⟩)
    exact ⟨List.mem_map.mpr ⟨_,mr,rfl⟩,List.mem_map.mpr ⟨p.1,(A.gen_mem mp).1,rfl⟩⟩
  simpa [es,rows,cols] using ext rows cols es distinct support (A.four_avoids d ds)

theorem cost_on_represented_runs {ds : List Nat} (nd : ds.Nodup)
    {B : Nat→Nat→Nat} (ext : Bound AvoidFour B) :
    A.degreeOfDates ds≤ds.length+4*n+B (A.representedRuns false ds).length ds.length+
      B (A.representedRuns true ds).length ds.length := by
  have all := A.split_rays nd
  have left := A.split_runs (d:=false) nd
  have right := A.split_runs (d:=true) nd
  have fl := A.selected_representation false nd ext
  have fr := A.selected_representation true nd ext
  omega

end
end DequeTraversal.Trace
