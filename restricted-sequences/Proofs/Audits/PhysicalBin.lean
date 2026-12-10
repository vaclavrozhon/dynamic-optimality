import Audits.OscillatorFinite
import Audits.PhysicalRankStep
import Init.Data.List.Sort.Lemmas

/-! Reconstruction of the physical dyadic calendar on true keys, actual
FAR-date lists, and an arbitrary subset of near rows. Its chronological
pieces are computed from the true deaths. Both order obstructions required
by the OR receipt are proved using the physical stamp and window rules. -/

namespace DequePhysicalBin
open DequeCalendar DequeOscillator DequeSwitch
open DequeTransport DequeTransport.Trace

private def cellWeak (x y : Cell) := decide (x.row<y.row ∨ (x.row=y.row ∧ y.key≤x.key))

def sorted (xs : List Cell) := xs.mergeSort cellWeak

theorem sorted_mem {xs : List Cell} {v : Cell} : v∈sorted xs↔v∈xs :=
  (List.mergeSort_perm xs cellWeak).mem_iff

theorem sorted_before (xs : List Cell) (unique : (xs.map (fun e=>(e.row,e.key))).Nodup) :
    (sorted xs).Pairwise Before := by
  have transitive (x y z : Cell) (a : cellWeak x y) (b : cellWeak y z) : cellWeak x z := by
    simp [cellWeak] at *; omega
  have all (x y : Cell) : (cellWeak x y || cellWeak y x)=true := by simp [cellWeak]; omega
  have order := List.pairwise_mergeSort transitive all xs
  have nd : ((sorted xs).map (fun e=>(e.row,e.key))).Nodup :=
    ((List.mergeSort_perm xs cellWeak).map _).nodup_iff.mpr unique
  have diff : (sorted xs).Pairwise (fun x y=> (x.row,x.key)≠(y.row,y.key)) := List.pairwise_map.mp nd
  exact (order.and diff).imp (by
    intro x y pair
    obtain ⟨ord,ne⟩ := pair; simp [cellWeak] at ord; unfold Before
    by_cases rr : x.row=y.row
    · have nn : x.key≠y.key := by intro eq; exact ne (Prod.ext rr eq)
      omega
    · omega)

/-- A stable three-key window between two genuine calendar dates. The
projection records endpoint and pivot contacts on the relevant rows. -/
structure SealView (cal : Calendar) (l x r a b : Nat) where
  initial : Window
  first : Row
  later : List Row
  fresh : Fresh initial first
  legal : Legal (step initial first) later
  left : cal.touch l a → leftHit initial first
  right : cal.touch r a → rightHit initial first
  pivot : cal.touch x b → During pivotHit (step initial first) later

/-- Operational interval projections for the physical sealing statement. -/
def Sealing (cal : Calendar) : Prop := ∀{l x r a b},
  cal.death l<cal.death x → cal.death x<cal.death r → a<b →
  cal.birth l<a → b<cal.death l → cal.birth x<a → b<cal.death x → cal.birth r<a → b<cal.death r →
  Nonempty (SealView cal l x r a b)

private def fee (d t : Nat) := if d<t then 2 else if d=t then 1 else 0

/-- A target death is a singleton chronological piece. -/
def deathPiece (ds : List Nat) (t : Nat) := (ds.map (fun d=>fee d t)).sum

private theorem fee_mono (d : Nat) {a b : Nat} (ord : a≤b) : fee d a≤fee d b := by
  unfold fee; (repeat' split) <;> omega

theorem deathPiece_mono (ds : List Nat) {a b : Nat} (ord : a≤b) : deathPiece ds a≤deathPiece ds b := by
  induction ds with
  | nil => simp [deathPiece]
  | cons d ds ih => exact Nat.add_le_add (fee_mono d ord) ih

theorem deathPiece_cap (ds : List Nat) (t : Nat) : deathPiece ds t≤2*ds.length := by
  induction ds with
  | nil => simp [deathPiece]
  | cons d ds ih =>
    change fee d t+deathPiece ds t≤2*(ds.length+1)
    have p : fee d t≤2 := by unfold fee; (repeat' split) <;> omega
    rw [Nat.mul_succ]; omega

theorem deathPiece_separates (ds : List Nat) {d a b : Nat} (mem : d∈ds) (before : a<d) (after : d≤b) :
    deathPiece ds a<deathPiece ds b := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    change fee x a+deathPiece xs a<fee x b+deathPiece xs b
    rcases List.mem_cons.mp mem with eq | tail
    · subst x
      have step : fee d a<fee d b := by unfold fee; (repeat' split) <;> omega
      exact Nat.add_lt_add_of_lt_of_le step (deathPiece_mono xs (by omega))
    · exact Nat.add_lt_add_of_le_of_lt (fee_mono x (by omega)) (ih tail)

theorem activity_range {n : Nat} (p : 0<n) : n≤2^(activityBin n) ∧ 2^(activityBin n)+1≤3*n := by
  by_cases tiny : n≤1
  · have eq : n=1 := by omega
    subst n; decide
  · have live : n-1≠0 := by omega
    have high := Nat.lt_log2_self (n:=n-1)
    have low := Nat.log2_self_le live
    simp [activityBin,tiny,Nat.pow_succ] at *
    omega

def physicalFar (cal : Calendar) (keys : List Nat) (dates : Nat→List Nat) :=
  keys.flatMap (fun x=>(dates x).map (fun t=>(cal.death x,t)))

theorem far_length (cal : Calendar) (keys : List Nat) (dates : Nat→List Nat) :
    (physicalFar cal keys dates).length=(keys.map (fun x=>(dates x).length)).sum := by
  induction keys with
  | nil => simp [physicalFar]
  | cons x xs ih => simp [physicalFar] at *

private theorem volume {cal : Calendar} (keys : List Nat) (dates : Nat→List Nat) (j : Nat)
    (inClass : ∀x∈keys, 0<(dates x).length ∧ activityBin (dates x).length=j) :
    (2^j+1)*keys.length≤3*(physicalFar cal keys dates).length := by
  rw [far_length]
  induction keys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨pos,eq⟩ := inClass x List.mem_cons_self
    have single := (activity_range pos).2
    rw [eq] at single
    have rest := ih (fun z hz=>inClass _ (List.mem_cons_of_mem _ hz))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add]; omega

private theorem far_bounded (cal : Calendar) (dates : Nat→List Nat) (e : Entry cal)
    (known : ∀t,cal.far e.key t → t∈dates e.key) : (activity cal e).length≤(dates e.key).length := by
  classical
  have nd : (activity cal e).Nodup := List.filter_sublist.nodup List.nodup_range
  apply nd.length_le_of_subset
  intro t ht
  exact known t (of_decide_eq_true (List.mem_filter.mp ht).2).2

/-- Literal mark certificates on the indicated selected rows, for the whole
positive class of physical target names. Every key's far list is independent
of the chosen rows. -/
structure Input (cal : Calendar) (j : Nat) where
  keys : List Nat
  dates : Nat→List Nat
  rows : List Nat
  marks : List Cell
  ordered : marks.Pairwise Before
  rowKnown : ∀e∈marks,e.row∈rows
  classTest : ∀x∈keys, 0<(dates x).length ∧ activityBin (dates x).length=j
  farKnown : ∀x∈keys, ∀t,cal.far x t → t∈dates x
  cert : ∀e∈marks,∃v : Entry cal, v.row=e.row ∧ v.date=e.date ∧ cal.death v.key=e.key ∧ v.key∈keys

namespace Input

private theorem born {cal : Calendar} (v : Entry cal) : cal.birth v.key<v.row :=
  Nat.lt_trans (cal.farLive v.farMark).1 v.dateBefore

private theorem same_cell {cal : Calendar} (e z : Entry cal) (row : e.row=z.row) (name : cal.death e.key=cal.death z.key) :
    e.date=z.date := by
  have key := cal.deathUnique name
  have left := e.latest (key ▸ z.farMark) (by rw [row]; exact z.dateBefore)
  have right := z.latest (key ▸ e.farMark) (by rw [←row]; exact e.dateBefore)
  omega

def history {cal : Calendar} {j : Nat} (s : Input cal j) (geom : Sealing cal) : History where
  marks := s.marks
  rows := s.rows
  far := physicalFar cal s.keys s.dates
  block := deathPiece (s.keys.map cal.death)
  blockCount := 2*s.keys.length+1
  ordered := s.ordered
  row_mem := s.rowKnown
  far_mem := by
    intro e he
    obtain ⟨v,_,dv,key,mem⟩ := s.cert e he
    exact List.mem_flatMap.mpr ⟨v.key,mem,List.mem_map.mpr ⟨v.date,s.farKnown v.key mem v.date v.farMark,by simp [dv,key]⟩⟩
  date_before := by
    intro e he; obtain ⟨v,rv,dv,_,_⟩ := s.cert e he; simpa [←rv,←dv] using v.dateBefore
  piece_bound := by
    intro e _; have bound := deathPiece_cap (s.keys.map cal.death) e.row; simp at bound; omega
  mono := fun h=>deathPiece_mono _ h
  uniqueKey := by
    intro e he z hz row same
    obtain ⟨a,ar,ad,ak,_⟩ := s.cert e he
    obtain ⟨b,br,bd,bk,_⟩ := s.cert z hz
    have eq := same_cell a b (by omega) (by omega)
    cases e; cases z; simp_all
  flanks := by
    intro e he z hz key block time l hl r hr rl rr lx xr
    obtain ⟨a,ar,_,ak,_⟩ := s.cert e he
    obtain ⟨b,br,_,bk,_⟩ := s.cert z hz
    obtain ⟨p,pr,_,pk,pm⟩ := s.cert l hl
    obtain ⟨q,qr,_,qk,qm⟩ := s.cert r hr
    have ab : a.key=b.key := cal.deathUnique (by omega)
    have lives (y : Entry cal) (mem : y.key∈s.keys) (on : y.row=e.row) : b.row<cal.death y.key := by
      apply Nat.lt_of_not_ge
      intro dead
      have distinct := deathPiece_separates (s.keys.map cal.death) (List.mem_map.mpr ⟨y.key,mem,rfl⟩)
        (by have := y.targetSurvives; omega : e.row<cal.death y.key) (by omega : cal.death y.key≤z.row)
      omega
    have bl := born p; have bx := born a; have bt := born q
    have liveB := b.targetSurvives
    obtain ⟨view⟩ := geom (l:=p.key) (x:=a.key) (r:=q.key) (a:=e.row) (b:=z.row)
      (by omega) (by omega) time (by omega) (by have := lives p pm (by omega); omega)
      (by omega) (by rw [ab]; omega) (by omega) (by have := lives q qm (by omega); omega)
    apply forbidden_co_stamp view.fresh view.legal (view.pivot (by rw [ab,←br]; exact b.nearMark))
    exact ⟨view.left (by rw [←rl,←pr]; exact p.nearMark),view.right (by rw [←rr,←qr]; exact q.nearMark)⟩
  barrier := by
    intro e he z hz t ht ez zt et near
    obtain ⟨a,ar,_,ak,_⟩ := s.cert e he
    obtain ⟨b,br,bd,bk,_⟩ := s.cert z hz
    obtain ⟨c,cr,_,ck,_⟩ := s.cert t ht
    have same := cal.deathUnique (by omega : cal.death a.key=cal.death c.key)
    have live := c.targetSurvives
    have floor := cal.stampPersists a.nearMark (by omega : a.row<b.row) (by rw [same]; omega)
    have cut := b.qualifies (z:=a.key) (by have := born a; omega) (by rw [same]; omega) (by omega)
    omega

/-- Universal physical cost of one dyadic class on the specified true rows.
The temporal cut and all its row and column bounds are constructed here. -/
theorem single_bin {cal : Calendar} {j : Nat} (s : Input cal j) (geom : Sealing cal) :
    s.marks.length≤2*s.rows.length+(3+9*(4*16384*(1+(2*16384+1)*16)))*(physicalFar cal s.keys s.dates).length := by
  by_cases empty : s.keys=[]
  · have none : s.marks=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he; obtain ⟨v,_,_,_,hm⟩ := s.cert e he; simp [empty] at hm
    simp [none]
  · let h := s.history geom
    have phys : h.Realization cal (2^j) := by
      constructor
      intro e he
      obtain ⟨v,rv,dv,name,mem⟩ := s.cert e he
      obtain ⟨pos,eq⟩ := s.classTest _ mem
      have cap := (activity_range pos).1
      rw [eq] at cap
      exact ⟨v,rv,dv,name,Nat.le_trans (far_bounded cal s.dates v (s.farKnown v.key mem)) cap⟩
    have count : h.blockCount≤3*s.keys.length := by
      have := List.length_pos_iff.mpr empty
      change 2*s.keys.length+1≤_; omega
    exact h.single_bin_from_oscillator cal (2^j) (4*16384*(1+(2*16384+1)*16)) s.keys.length phys
      (fun n m ok=>DequeOscFinite.square _ (Nat.succ_pos _) n m ok) count (volume _ _ _ s.classTest)

end Input
end DequePhysicalBin
