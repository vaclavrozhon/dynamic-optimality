import Audits.DominanceFans
import Audits.DyadicPayment
import Audits.FiniteTransport

/-! Lifting geometric rank recoding to the genuine finite P trace. Candidates
are enumerated in original physical order, so neighboring unbroken slots
stitch two successive outward row heads without an auxiliary embedding. -/
namespace DequeRankStep
open DequeTransport DequePartial DequeDominance

def RowAdjacent : List (Option Site)→Prop
  | [] => True
  | x::xs => (∀p q, x=some p → xs.head?=some (some q) → p.x+p.gap≤q.x) ∧ RowAdjacent xs

private theorem first_all (f : Fan) (p : Site)
    (starts : ∀ q, f.sites.head?=some q → p.x+p.gap≤q.x) : ∀z∈f.sites, p.x+p.gap≤z.x := by
  cases all : f.sites with
  | nil => simp
  | cons q qs =>
    have initial := starts q (by simp [all])
    have ord := f.ordered
    rw [all,List.pairwise_cons] at ord
    intro z hz
    rcases List.mem_cons.mp hz with same|rest
    · rw [same]; exact initial
    · have after := ord.1 z rest; omega

private theorem assemble_row (slots : List (Option Site)) (width : Nat) (order : RowAdjacent slots)
    (cover : ∀p, some p∈slots → p.span=width) :
    ∃ (first : Fan) (rest : List Fan), first.width=width ∧ first.sites.head?=slots.head?.join ∧
      (first::rest).flatMap Fan.sites=slots.filterMap id ∧
      (first::rest).length=(slots.filter Option.isNone).length+1 := by
  let blank : Fan := ⟨width,[],by simp,by simp⟩
  induction slots with
  | nil => exact ⟨blank,[],rfl,rfl,rfl,rfl⟩
  | cons head tail ih =>
    obtain ⟨adj,roll⟩ := order
    obtain ⟨headF,rest,w,edge,flat,num⟩ := ih roll (fun _ m => cover _ (List.mem_cons_of_mem _ m))
    cases head with
    | none =>
      refine ⟨blank,headF::rest,rfl,rfl,?_,?_⟩
      · change (headF::rest).flatMap Fan.sites=tail.filterMap id; exact flat
      · simp only [List.length_cons,List.filter_cons,Option.isNone_none,↓reduceIte] at num ⊢; omega
    | some p =>
      have start_bound : ∀q, headF.sites.head?=some q → p.x+p.gap≤q.x := by
        intro q hit
        rw [edge] at hit
        apply adj p q rfl
        cases e : tail.head? with
        | none => simp [e] at hit
        | some m => simpa [e] using congrArg some hit
      let extend : Fan := ⟨width,p::headF.sites,by
        intro q hq; rcases List.mem_cons.mp hq with eq|old
        · subst q; exact cover p List.mem_cons_self
        · exact (headF.cover q old).trans w,
        List.pairwise_cons.mpr ⟨first_all headF p start_bound,headF.ordered⟩⟩
      refine ⟨extend,rest,rfl,rfl,?_,?_⟩
      · exact congrArg (p::·) flat
      · simpa only [List.filter_cons,Option.isNone_some,Bool.false_eq_true,↓reduceIte,List.length_cons] using num

theorem row_fans (slots : List (Option Site)) (width : Nat) (order : RowAdjacent slots)
    (cover : ∀p, some p∈slots → p.span=width) :
    ∃ fs : List Fan, fs.flatMap Fan.sites=slots.filterMap id ∧
      fs.length=(slots.filter Option.isNone).length+1 := by
  obtain ⟨first,rest,_,_,a,b⟩ := assemble_row slots width order cover
  exact ⟨first::rest,a,b⟩

private theorem along_range (m : Nat→Option Site) (first width : Nat)
    (chain : ∀i p q, m i=some p → m (i+1)=some q → p.x+p.gap≤q.x) :
    RowAdjacent ((List.range' first width).map m) := by
  induction width generalizing first with
  | zero => trivial
  | succ w ih =>
    rw [List.range'_succ,List.map_cons]
    constructor
    · intro p q a h
      cases w with
      | zero => simp at h
      | succ n => simpa [List.range'_succ] using (chain first p q a (by simpa [List.range'_succ] using h))
    · exact ih (first+1)

theorem rows_fans (indices : List Nat) (rows : Nat→List (Option Site)) (width : Nat→Nat)
    (conditions : ∀r∈indices, RowAdjacent (rows r) ∧ ∀ p, some p∈rows r → p.span=width r) :
    ∃ fs : List Fan, fs.flatMap Fan.sites=(indices.flatMap rows).filterMap id ∧
      fs.length=((indices.flatMap rows).filter Option.isNone).length+indices.length := by
  induction indices with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨tail,flatten,len⟩ := ih (fun r hr => conditions r (List.mem_cons_of_mem _ hr))
    obtain ⟨adj,cover⟩ := conditions x List.mem_cons_self
    obtain ⟨head,fl,nn⟩ := row_fans (rows x) (width x) adj cover
    refine ⟨head++tail,?_,?_⟩
    · simp only [List.flatMap_append,List.flatMap_cons,List.filterMap_append,fl,flatten]
    · simp only [List.length_append,nn,len,List.flatMap_cons,List.filter_append,List.length_cons]; omega

def forward (T : Trace) (h : Nat→Nat) (e : Slot) : Option Slot :=
  (T.P e).bind (fun a => if h e.row≤h a.row then some a else none)

theorem forward_spec (T : Trace) (h : Nat→Nat) (e a : Slot) :
    forward T h e=some a ↔ T.P e=some a ∧ h e.row≤h a.row := by
  cases step : T.P e with
  | none => simp [forward,step]
  | some b =>
    by_cases rank : h e.row≤h b.row
    · simp [forward,step,rank]; intro eq; simpa [←eq] using rank
    · by_cases eq : b=a
      · subst a; simp [forward,step,rank]
      · simp [forward,step,rank,eq]

def genuine (T : Trace) (e : Slot) := decide (e.pos+1<T.width e.row) && (T.previous e).isSome

def good (T : Trace) (h : Nat→Nat) (e : Slot) := genuine T e && (walk (forward T h) 3 e).isSome

def bases (T : Trace) (h : Nat→Nat) := T.slots.filter (good T h)

theorem bases_on_edges (T : Trace) (h : Nat→Nat) :
    bases T h=T.edges.filter (fun e => (walk (forward T h) 3 e).isSome) := by
  unfold bases Trace.edges good genuine
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _; exact Bool.and_comm ..

def site (T : Trace) (h : Nat→Nat) (e : Slot) : Site :=
  let row := fun i => (position (forward T h) e i).row
  ⟨h (row 1)-h (row 0),h (row 2)-h (row 1),h (row 3)-h (row 2)⟩

def cell (T : Trace) (h : Nat→Nat) (e : Slot) : Option Site :=
  if good T h e then some (site T h e) else none

private theorem three_steps (T : Trace) (h : Nat→Nat) (e : Slot) (g : good T h e)
    (i : Nat) (hi : i<3) :
    let v := position (forward T h) e
    T.P (v i)=some (v (i+1)) ∧ h (v i).row≤h (v (i+1)).row :=
  (forward_spec ..).1 (steps_live _ (Bool.and_eq_true_iff.mp g).2 i hi)

theorem span_cover (T : Trace) (h : Nat→Nat) (e : Slot) (g : good T h e) :
    (site T h e).span=rowSpan T h e.row := by
  obtain ⟨a,ha⟩ := three_steps T h e g 0 (by decide)
  obtain ⟨b,hb⟩ := three_steps T h e g 1 (by decide)
  obtain ⟨c,hc⟩ := three_steps T h e g 2 (by decide)
  have global := T.three_return a b c
  change (position (forward T h) e 3).row=T.G e.row at global
  unfold Site.span site rowSpan
  dsimp only
  rw [←global]
  change h e.row≤h (position (forward T h) e 1).row at ha
  change h (position (forward T h) e 1).row ≤ h (position (forward T h) e 2).row at hb
  change h (position (forward T h) e 2).row ≤ h (position (forward T h) e 3).row at hc
  change (h (position (forward T h) e 1).row-h e.row) +
    (h (position (forward T h) e 2).row-h (position (forward T h) e 1).row) +
    (h (position (forward T h) e 3).row-h (position (forward T h) e 2).row) =
    h (position (forward T h) e 3).row-h e.row
  omega

private theorem terminal_wait (T : Trace) {e a b c old : Slot}
    (age : T.previous e=some old) (p : T.P e=some a) (pp : T.P a=some b)
    (side : T.P (e.after 1)=some c) : b.row=c.row := by
  have side' : T.S e=some c := side
  have ae := T.jump_properties p
  have key := ae.2.2.2.2.trans (T.next_terminal e old age ((T.jump_spec ..).1 p).1)
  exact ((T.p_head pp).trans (congrArg T.release key)).trans (T.s_head age side').symm

/-- The two sides come from *adjacent physical positions* in the generating
near scan. This step makes no assumptions on a global fan ordering. -/
theorem adjacent_outward (T : Trace) (h : Nat→Nat) (e : Slot) (g : good T h e)
    (g' : good T h (e.after 1)) : (site T h e).x+(site T h e).gap=(site T h (e.after 1)).x := by
  obtain ⟨old,prev⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp g).1).2
  obtain ⟨a,ha⟩ := three_steps T h e g 0 (by decide)
  obtain ⟨b,hb⟩ := three_steps T h e g 1 (by decide)
  obtain ⟨c,hc⟩ := three_steps T h (e.after 1) g' 0 (by decide)
  have matchHead := terminal_wait T prev a b c
  change (position (forward T h) e 2).row=(position (forward T h) (e.after 1) 1).row at matchHead
  change h e.row≤h (position (forward T h) e 1).row at ha
  change h (position (forward T h) e 1).row≤h (position (forward T h) e 2).row at hb
  change (h (position (forward T h) e 1).row-h e.row) +
    (h (position (forward T h) e 2).row-h (position (forward T h) e 1).row) =
    h (position (forward T h) (e.after 1) 1).row-h e.row
  rw [←matchHead]
  omega

private theorem read_cell (T : Trace) (h : Nat→Nat) {e : Slot} {p : Site} (tag : cell T h e=some p) :
    p=site T h e ∧ good T h e := by
  unfold cell at tag
  split at tag
  · exact ⟨(Option.some.inj tag).symm,by assumption⟩
  · contradiction

theorem true_fans (T : Trace) (h : Nat→Nat) :
    ∃ fs : List Fan, fs.flatMap Fan.sites=(bases T h).map (site T h) ∧
      fs.length+(bases T h).length=T.slots.length+T.rowCount := by
  let rows := fun r => (T.rowSlots r).map (cell T h)
  have conditions (r : Nat) : RowAdjacent (rows r) ∧ ∀p, some p∈rows r → p.span=rowSpan T h r := by
    constructor
    · change RowAdjacent (((List.range (T.width r)).map (Slot.mk r)).map (cell T h))
      rw [List.map_map,List.range_eq_range']
      apply along_range
      intro i p q a b
      obtain ⟨rfl,ok⟩ := read_cell T h a
      obtain ⟨rfl,ok'⟩ := read_cell T h b
      exact Nat.le_of_eq (adjacent_outward T h ⟨r,i⟩ ok ok')
    · intro p hp
      obtain ⟨e,he,hp⟩ := List.mem_map.mp hp
      obtain ⟨rfl,ok⟩ := read_cell T h hp
      simpa only [((T.mem_rowSlots r e).1 he).1] using span_cover T h e ok
  obtain ⟨fs,flat,cnt⟩ := rows_fans (List.range T.rowCount) rows (rowSpan T h)
    (fun r _ => conditions r)
  have complete : (List.range T.rowCount).flatMap rows=T.slots.map (cell T h) := by
    simp [Trace.slots,rows,List.map_flatMap]
  rw [complete] at flat cnt
  have retained (xs : List Slot) : (xs.map (cell T h)).filterMap id=(xs.filter (good T h)).map (site T h) := by
    induction xs with
    | nil => rfl
    | cons e es ih => cases q : good T h e <;> simp [cell,q,ih]
  rw [retained] at flat
  refine ⟨fs,flat,?_⟩
  have size := size_partition (T.slots.map (cell T h)) id
  rw [retained] at size
  change _ = _ + ((T.slots.map (cell T h)).filter Option.isNone).length at size
  simp only [List.length_range] at cnt
  simp only [List.length_map] at size
  change fs.length+(T.slots.filter (good T h)).length=_
  omega

private theorem live_first (T : Trace) (h : Nat→Nat) {e : Slot} (g : good T h e) :
    forward T h e=some (position (forward T h) e 1) := by
  exact steps_live _ (Bool.and_eq_true_iff.mp g).2 0 (by decide)

private theorem forward_on (T : Trace) (h : Nat→Nat) : On T.edges (forward T h) := by
  constructor
  · intro e _ a jump; exact (T.mem_edges _).2 (T.jump_properties ((forward_spec ..).1 jump).1).1
  · intro e _ f _ a j k; exact T.jump_injective ((forward_spec ..).1 j).1 ((forward_spec ..).1 k).1

private theorem live_sum (xs : List Slot) (f : Slot→Option Slot) :
    xs.length=(xs.filter (fun e => (f e).isSome)).length+(missing xs f).length := by
  induction xs with
  | nil => simp [missing]
  | cons x xs ih => cases fx : f x <;> simp [missing,fx,List.filter] at * <;> omega

theorem forward_missing (T : Trace) (h : Nat→Nat) :
    (missing T.edges (forward T h)).length ≤ T.boundary+(T.edges.filter (T.declines h)).length := by
  let label := fun e : Slot => match T.P e with | none => Sum.inl e | some a => Sum.inr a
  let inventory : List (Sum Slot Slot) := (missing T.edges T.P).map .inl ++ (T.edges.filter (T.declines h)).map .inr
  have cost : (missing T.edges (forward T h)).length≤inventory.length := by
    apply inject_count _ _ label (T.nodup_edges.filter _)
    · intro e hf
      obtain ⟨he,dead⟩ := List.mem_filter.mp hf
      cases hp : T.P e with
      | none =>
        have un : e∈missing T.edges T.P := List.mem_filter.mpr ⟨he,by simp [hp]⟩
        simpa only [label,hp] using List.mem_append_left _ (List.mem_map_of_mem (f:=Sum.inl) un)
      | some a =>
        have dec : h a.row<h e.row := by
          by_cases ok : h e.row≤h a.row
          · simp [forward,hp,ok] at dead
          · omega
        have p := T.jump_properties hp
        have act : a∈T.edges.filter (T.declines h) := List.mem_filter.mpr
          ⟨(T.mem_edges _).2 p.1,by simpa [Trace.declines,p.2.1,Slot.after] using dec⟩
        simpa only [label,hp] using List.mem_append_right _ (List.mem_map_of_mem (f:=Sum.inr) act)
    · intro e _ f _ eq
      cases a : T.P e <;> cases b : T.P f <;> simp [label,a,b] at eq
      · exact eq
      · subst_vars; exact T.jump_injective a b
  have raw := T.failed_jump_bound 1 (by decide)
  change (missing T.edges T.P).length≤T.boundary at raw
  simp only [inventory,List.length_append,List.length_map] at cost
  omega

def omitted (T : Trace) (h : Nat→Nat) := missing T.edges (walk (forward T h) 3)

theorem bases_partition (T : Trace) (h : Nat→Nat) :
    T.edges.length=(bases T h).length+(omitted T h).length := by
  rw [bases_on_edges]; exact live_sum ..

theorem omitted_bound (T : Trace) (h : Nat→Nat) :
    (omitted T h).length ≤ 3*(T.boundary+(T.edges.filter (T.declines h)).length) :=
  Nat.le_trans (walk_missing T.edges T.nodup_edges (forward T h) (forward_on T h) 3)
    (Nat.mul_le_mul_left 3 (forward_missing T h))

def restricted (T : Trace) (h : Nat→Nat) (e : Slot) :=
  (forward T h e).bind (fun y => if y∈bases T h then some y else none)

private theorem restricted_spec (T : Trace) (h : Nat→Nat) {e y : Slot} :
    restricted T h e=some y ↔ forward T h e=some y ∧ y∈bases T h := by
  cases hop : forward T h e with
  | none => simp [restricted,hop]
  | some z =>
    by_cases yes : z∈bases T h
    · simp only [restricted,hop,Option.bind_some,yes,↓reduceIte,Option.some.injEq]; constructor
      · rintro rfl; exact ⟨rfl,yes⟩
      · exact And.left
    · by_cases same : z=y
      · subst y; simp [restricted,hop,yes]
      · simp [restricted,hop,yes,same]

private theorem base_edge (T : Trace) (h : Nat→Nat) {e : Slot} (ins : e∈bases T h) : e∈T.edges := by
  rw [bases_on_edges] at ins; exact (List.mem_filter.mp ins).1

private theorem restricted_on (T : Trace) (h : Nat→Nat) : On (bases T h) (restricted T h) := by
  constructor
  · intro e _ y hop; exact ((restricted_spec ..).1 hop).2
  · intro e he f hf y hop hop'
    exact (forward_on T h).injective e (base_edge T h he) f (base_edge T h hf) y
      ((restricted_spec ..).1 hop).1 ((restricted_spec ..).1 hop').1

private theorem restricted_omissions (T : Trace) (h : Nat→Nat) :
    (missing (bases T h) (restricted T h)).length ≤ (omitted T h).length := by
  let next := fun e => position (forward T h) e 1
  apply inject_count _ _ next ((T.nodup_slots.filter _).filter _)
  · intro e he
    obtain ⟨base,absent⟩ := List.mem_filter.mp he
    have p : forward T h e=some (next e) := live_first T h (List.mem_filter.mp base).2
    have dest := (forward_on T h).closed e (base_edge T h base) (next e) p
    have missingNext : next e∉bases T h := by
      intro mem; have ok := (restricted_spec ..).2 ⟨p,mem⟩
      simp [ok] at absent
    apply List.mem_filter.mpr
    refine ⟨dest,?_⟩
    rw [bases_on_edges] at missingNext
    cases q : walk (forward T h) 3 (next e) with
    | none => simp
    | some y => exact False.elim (missingNext (List.mem_filter.mpr ⟨dest,by simp [q]⟩))
  · intro e he f hf same
    have eB := (List.mem_filter.mp he).1
    have fB := (List.mem_filter.mp hf).1
    have ep : forward T h e=some (next e) := live_first T h (List.mem_filter.mp eB).2
    have fp : forward T h f=some (next f) := live_first T h (List.mem_filter.mp fB).2
    rw [←same] at fp
    exact (forward_on T h).injective _ (base_edge T h eB) _ (base_edge T h fB) _ ep fp

private theorem shift_pairs (T : Trace) (h : Nat→Nat) {e f : Slot} (hop : restricted T h e=some f) :
    rightPair (site T h e)=leftPair (site T h f) := by
  obtain ⟨go,base⟩ := (restricted_spec ..).1 hop
  have ok := (Bool.and_eq_true_iff.mp (List.mem_filter.mp base).2).2
  have shift (i : Nat) (small : i≤3) : position (forward T h) e (i+1)=position (forward T h) f i := by
    have live := prefix_live _ ok i small
    unfold position
    rw [walk,go,Option.bind_some,live,Option.getD_some,Option.getD_some]
  unfold leftPair rightPair site
  dsimp only
  rw [shift 0 (by decide),shift 1 (by decide),shift 2 (by decide)]

def irregular (T : Trace) (h : Nat→Nat) := (bases T h).filter (fun e => (site T h e).failed)

theorem irregular_bound (T : Trace) (h : Nat→Nat) :
    (irregular T h).length ≤14*(T.slots.length-T.edges.length+T.rowCount)+16*(omitted T h).length := by
  obtain ⟨fans,flat,number⟩ := true_fans T h
  obtain ⟨l,r,balance,ll,rl⟩ := margins (bases T h) (T.nodup_slots.filter _) (restricted T h)
    (restricted_on T h) (fun e => leftPair (site T h e)) (fun e => rightPair (site T h e))
    (fun _ _ _ hop => shift_pairs T h hop)
  have shift : ((fans.flatMap Fan.sites).map leftPair++l).Perm ((fans.flatMap Fan.sites).map rightPair++r) := by
    rw [flat]; simpa only [List.map_map,Function.comp_def] using balance
  have bad := irregular_sites fans l r shift
  rw [flat,List.filter_map,List.length_map,ll,rl] at bad
  change (irregular T h).length ≤ _ at bad
  have omittedCost := restricted_omissions T h
  have count := bases_partition T h
  have subset : T.edges ⊆ T.slots := by intro e he; exact (T.mem_slots _).2 ((T.mem_edges _).1 he).1
  have total := T.nodup_edges.length_le_of_subset subset
  omega

def advance (T : Trace) (h : Nat→Nat) (e : Slot) : Option Slot :=
  if good T h e && !(site T h e).failed then forward T h e else none

private theorem advance_facts (T : Trace) (h : Nat→Nat) {e y : Slot} (hop : advance T h e=some y) :
    good T h e ∧ safe (site T h e).x (site T h e).gap (site T h e).y ∧ forward T h e=some y := by
  unfold advance at hop
  split at hop
  · next ok =>
      obtain ⟨g,n⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨g,by simpa [Site.failed] using n,hop⟩
  · contradiction

private theorem advance_on (T : Trace) (h : Nat→Nat) : On T.edges (advance T h) := by
  constructor
  · intro e he a step; exact (forward_on T h).closed _ he _ (advance_facts T h step).2.2
  · intro e he f hf a p q
    exact (forward_on T h).injective _ he _ hf _ (advance_facts T h p).2.2 (advance_facts T h q).2.2

theorem advance_missing (T : Trace) (h : Nat→Nat) :
    (missing T.edges (advance T h)).length≤(omitted T h).length+(irregular T h).length := by
  have sub : missing T.edges (advance T h) ⊆ omitted T h ++ irregular T h := by
    intro e he
    obtain ⟨edge,dead⟩ := List.mem_filter.mp he
    cases q : (walk (forward T h) 3 e).isSome with
    | false =>
      apply List.mem_append_left
      apply List.mem_filter.mpr
      exact ⟨edge,by cases eq : walk (forward T h) 3 e <;> simp_all⟩
    | true =>
      have included : e∈bases T h := by rw [bases_on_edges]; exact List.mem_filter.mpr ⟨edge,q⟩
      have go := (List.mem_filter.mp included).2
      apply List.mem_append_right _ (List.mem_filter.mpr ⟨included,?_⟩)
      cases bad : (site T h e).failed with
      | true => rfl
      | false => simp [advance,go,bad,live_first T h go] at dead
  have count := List.Nodup.length_le_of_subset (T.nodup_edges.filter _) sub
  simpa only [missing,List.length_append] using count

private theorem position_add {f : Slot→Option Slot} {x : Slot} {n : Nat} (finish : (walk f n x).isSome)
    (a b : Nat) (usable : a+b≤n) : position f (position f x a) b=position f x (a+b) := by
  have earlier := prefix_live f finish a (by omega)
  have total := prefix_live f finish (a+b) usable
  rw [walk_append,earlier,Option.bind_some] at total
  change (walk f b (position f x a)).getD _=position f x (a+b)
  rw [total,Option.getD_some]

private theorem five_chronological (T : Trace) (h : Nat→Nat) (cap : Nat) (e : Slot)
    (range : ∀r, h r≤cap) (alive : (walk (advance T h) 5 e).isSome) :
    let y := position (forward T h) e 1
    forward T h e=some y ∧ rowRank T h cap e.row≤rowRank T h cap y.row ∧
      (h e.row<h y.row → rowRank T h cap e.row<rowRank T h cap y.row) := by
  let W := position (advance T h) e
  let v := position (forward T h) e
  have land (i : Nat) (ok : i<5) : advance T h (W i)=some (W (i+1)) := steps_live _ alive _ ok
  have marked (i : Nat) (ok : i<5) := advance_facts T h (land i ok)
  have basePath (i : Nat) (ok : i≤5) : walk (forward T h) i e=some (W i) :=
    match_path (forward T h) W (fun j hj => (marked j hj).2.2) i ok
  have wEq (i : Nat) (ok : i≤5) : v i=W i := by
    change (walk (forward T h) i e).getD e=_
    simp [basePath i ok]
  have long : (walk (forward T h) 7 e).isSome := by
    have last := (Bool.and_eq_true_iff.mp (marked 4 (by decide)).1).2
    rw [show 7=4+3 by decide,walk_append,basePath 4 (by decide),Option.bind_some]
    exact last
  have p (i : Nat) (ok : i<7) := (forward_spec T h (v i) (v (i+1))).1 (steps_live _ long i ok)
  have located (i : Nat) (ok : i<5) : site T h (W i) =
      ⟨chainGap h v i,chainGap h v (i+1),chainGap h v (i+2)⟩ := by
    rw [←wEq i (by omega)]
    have e0 := position_add long i 0 (by omega)
    have e1 := position_add long i 1 (by omega)
    have e2 := position_add long i 2 (by omega)
    have e3 := position_add long i 3 (by omega)
    unfold site chainGap v
    dsimp only
    rw [e0,e1,e2,e3]; rfl
  have certified (i : Nat) (ok : i<5) : safe (chainGap h v i) (chainGap h v (i+1)) (chainGap h v (i+2)) := by
    have taken := (marked i ok).2.1
    rw [located i ok] at taken
    exact taken
  have goodRank := true_seven T h cap v range (fun i hi => (p i hi).1) (fun i hi => (p i hi).2) certified
  exact ⟨steps_live _ long 0 (by decide),goodRank⟩

def oldRow (T : Trace) (e : Slot) := ((T.previous e).map Slot.row).getD 0

/-- The initial target subset stays fixed throughout all recodings. Defects
include nonmonotone arcs everywhere, and also tied selected arcs. -/
def invalid (T : Trace) (h : Nat→Nat) (wanted : Slot→Bool) (e : Slot) : Bool :=
  decide (h e.row<h (oldRow T e) ∨ (wanted e ∧ h e.row≤h (oldRow T e)))

def defects (T : Trace) (h : Nat→Nat) (wanted : Slot→Bool) := T.edges.filter (invalid T h wanted)

private theorem nondecreasing_image (T : Trace) (h : Nat→Nat) (b : Nat) (wanted : Slot→Bool)
    (range : ∀r, h r≤b) (e : Slot) (live : (walk (advance T h) 5 e).isSome) :
    let z := position (forward T h) e 1
    z∈T.edges ∧ (invalid T h wanted z=false → invalid T (rowRank T h b) wanted z=false) := by
  let z := position (forward T h) e 1
  obtain ⟨step,order,strict⟩ := five_chronological T h b e range live
  have p := T.jump_properties ((forward_spec ..).1 step).1
  have time : oldRow T z=e.row := by simp [oldRow,z,p.2.1,Slot.after]
  refine ⟨(T.mem_edges _).2 p.1,?_⟩
  intro clean
  dsimp only [z] at time
  simp only [invalid,time,decide_eq_false_iff_not] at clean ⊢
  rintro (bad | ⟨selected,tied⟩)
  · exact Nat.not_lt_of_ge order bad
  · have oldUp : h e.row<h (position (forward T h) e 1).row :=
      Nat.lt_of_not_ge (fun held => clean (Or.inr ⟨selected,held⟩))
    exact Nat.not_le_of_gt (strict oldUp) tied

theorem step_defects (T : Trace) (h : Nat→Nat) (cap : Nat) (wanted : Slot→Bool) (range : ∀r, h r≤cap) :
    (defects T (rowRank T h cap) wanted).length ≤ (defects T h wanted).length +
       5*((omitted T h).length+(irregular T h).length) := by
  let travel := walk (advance T h) 5
  let full := T.edges.filter (fun e => (travel e).isSome)
  let young := rowRank T h cap
  let clean := T.edges.filter (fun z => !(invalid T young wanted z))
  let old := defects T h wanted
  let move := fun e => position (forward T h) e 1
  have available : full.length≤old.length+clean.length := by
    have sub : full.length≤(old++clean).length := by
      apply inject_count _ _ move (T.nodup_edges.filter _)
      · intro e he
        have live := (List.mem_filter.mp he).2
        obtain ⟨inside,new⟩ := nondecreasing_image T h cap wanted range e live
        cases mark : invalid T h wanted (move e) with
        | true => exact List.mem_append_left _ (List.mem_filter.mpr ⟨inside,mark⟩)
        | false => exact List.mem_append_right _ (List.mem_filter.mpr ⟨inside,by simp [young,move] at *; exact new mark⟩)
      · intro e he f hf same
        have a := (five_chronological T h cap e range (List.mem_filter.mp he).2).1
        have b := (five_chronological T h cap f range (List.mem_filter.mp hf).2).1
        change forward T h e=some (move e) at a
        change forward T h f=some (move f) at b
        rw [←same] at b
        exact (forward_on T h).injective e (List.mem_filter.mp he).1 f (List.mem_filter.mp hf).1 _ a b
    simpa only [List.length_append] using sub
  have splitBad := (List.filter_append_perm (invalid T young wanted) T.edges).length_eq
  change (defects T young wanted ++ clean).length=T.edges.length at splitBad
  rw [List.length_append] at splitBad
  have travelCount := live_sum T.edges travel
  change T.edges.length=full.length+(missing T.edges travel).length at travelCount
  have holes := walk_missing T.edges T.nodup_edges (advance T h) (advance_on T h) 5
  have one := advance_missing T h
  change (missing T.edges travel).length≤_ at holes
  change (defects T young wanted).length≤old.length+_
  omega

def trueSize (T : Trace) (L : T.Ledger) := T.rowCount+L.streams.length+(L.streams.map Trace.farCount).sum

private theorem bad_if_decline (T : Trace) (h : Nat→Nat) (wanted : Slot→Bool) (e : Slot) :
    T.declines h e → invalid T h wanted e := by
  simp only [Trace.declines,invalid,oldRow,decide_eq_true_eq]
  exact fun bad => decide_eq_true (Or.inl bad)

theorem one_step (T : Trace) (L : T.Ledger) (h : Nat→Nat) (b : Nat) (wanted : Slot→Bool)
    (cap : ∀r, h r≤b) :
    trueSize T L+(defects T (rowRank T h b) wanted).length ≤
      651*(trueSize T L+(defects T h wanted).length) := by
  have sub : T.edges.filter (T.declines h) ⊆ defects T h wanted := by
    intro e he; obtain ⟨inside,decl⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨inside,bad_if_decline T h wanted e decl⟩
  have dec := List.Nodup.length_le_of_subset (T.nodup_edges.filter _) sub
  have errors := step_defects T h b wanted cap
  have ir := irregular_bound T h
  have om := omitted_bound T h
  have basics := T.true_contact_coverage L
  have waitCost := T.unmatched_accounting L
  unfold Trace.boundary at om
  unfold trueSize
  omega

private def Feasible (T : Trace) (L : T.Ledger) (wanted : Slot→Bool) (b m : Nat) : Prop :=
  ∃ h : Nat→Nat, (∀r, h r≤b) ∧ trueSize T L+(defects T h wanted).length≤m

theorem recode_to_sixteen (T : Trace) (L : T.Ledger) (h : Nat→Nat) (b : Nat) (wanted : Slot→Bool)
    (cap : ∀r, h r≤b) :
    ∃ finalRank : Nat→Nat, (∀r, finalRank r≤16) ∧ trueSize T L+(defects T finalRank wanted).length ≤
      651^(2*Trace.logStar b)*(trueSize T L+(defects T h wanted).length) := by
  refine iterate_rank (Feasible T L wanted) 651 (by decide) ?_ ?_ b _ ?_
  · rintro n m n' m' cap' budget ⟨rank,inside,err⟩
    exact ⟨rank,fun v => Nat.le_trans (inside v) cap',Nat.le_trans err budget⟩
  · rintro n m ⟨rank,inside,err⟩
    exact ⟨rowRank T rank n, rowRank_bound T rank n inside,
      Nat.le_trans (one_step T L rank n wanted inside) (Nat.mul_le_mul_left 651 err)⟩
  · exact ⟨h,cap,Nat.le_refl _⟩

theorem low_rank_contacts (T : Trace) (L : T.Ledger) (h : Nat→Nat) (b : Nat) (pick : Nat→Bool)
    (cap : ∀r, h r≤b) :
    (T.slots.filter (fun e => pick e.row)).length ≤
      67*(651^(2*Trace.logStar b)*(trueSize T L+(defects T h (fun e => pick e.row)).length)) := by
  let wanted := fun e : Slot => pick e.row
  obtain ⟨rank,closed,final⟩ := recode_to_sixteen T L h b wanted cap
  have count := T.selected_physical_contacts L rank 16 pick (invalid T rank wanted)
    (fun a _ => by have r := closed a.row; unfold Trace.positiveSpan; omega)
    (fun e _ => bad_if_decline T rank wanted e) (by
      intro e _ selected valid
      have oldUp : rank (oldRow T e)<rank e.row := Nat.lt_of_not_ge (fun h => by
        have bad : invalid T rank wanted e := decide_eq_true (Or.inr ⟨selected,h⟩)
        simp [valid] at bad)
      exact Nat.sub_pos_of_lt oldUp)
  have small : DequeSpan.bits 16=5 := by decide
  rw [small] at count
  change _ ≤ _ + (T.edges.filter (invalid T rank wanted)).length+_ at count
  change (T.slots.filter wanted).length≤67*(651^(2*Trace.logStar b)*(trueSize T L+(defects T h wanted).length))
  unfold defects at final ⊢
  unfold trueSize at final ⊢
  change (T.slots.filter wanted).length≤_ at count
  omega

private theorem growth_seed (T : Trace) (w : Nat→Nat) (K : Nat) :
    let h := fun r => min (Trace.logStar (w r)) (Trace.logStar K)
    defects T h (fun e => decide (w e.row≤K)) ⊆ T.growthFailures w := by
  dsimp only
  intro e he
  obtain ⟨edge,invalidE⟩ := List.mem_filter.mp he
  apply List.mem_filter.mpr
  refine ⟨edge,?_⟩
  have mark : w e.row≤2^w (oldRow T e) := by
    apply Nat.le_of_not_gt; intro jump
    have growth := Trace.logStar_jump jump
    simp only [invalid,decide_eq_true_eq] at invalidE
    rcases invalidE with falls|⟨low,stays⟩
    · omega
    · have head := Trace.logStar_mono low; omega
  exact decide_eq_true mark

/-- Actual low-weight near contacts after every logarithmic rank recoding.
The inputs are the canonical finite trace and per-lifetime FAR ledger. The
size of the physical exponential-growth exception set remains explicit. -/
theorem tower_logstar_contacts (T : Trace) (L : T.Ledger) (w : Nat→Nat) (K : Nat) :
    (T.slots.filter (fun e => decide (w e.row≤K))).length ≤
      67*(651^(2*Trace.logStar (Trace.logStar K))*(trueSize T L+(T.growthFailures w).length)) := by
  let h := fun r => min (Trace.logStar (w r)) (Trace.logStar K)
  let pick := fun r => decide (w r≤K)
  have cap := low_rank_contacts T L h (Trace.logStar K) pick (fun r => Nat.min_le_right _ _)
  have seed := List.Nodup.length_le_of_subset (T.nodup_edges.filter _) (growth_seed T w K)
  have proportion : trueSize T L+(defects T h (fun e => pick e.row)).length ≤ trueSize T L+(T.growthFailures w).length :=
    Nat.add_le_add_left seed _
  exact Nat.le_trans cap (Nat.mul_le_mul_left 67 (Nat.mul_le_mul_left _ proportion))

/-- The finite physical rank theorem, with the uniform single-bin O(r+U_j)
estimate as its only nonlocal counting hypothesis. The explicit constants
are a conservative account of the intermediate exceptions. -/
theorem genuine_logstar_rank (T : Trace) (L : T.Ledger) (activity weight : Nat→Nat) (C K : Nat)
    (dom : ∀ e∈T.edges, activity (T.key e)≤weight (T.release (T.key e)))
    (zero : (T.edges.filter (fun e => decide (activity (T.key e)=0))).length≤T.rowCount)
    (spending : ((List.range T.rowCount).map weight).sum≤(L.streams.map Trace.farCount).sum)
    (bin : ∀ j, (T.edges.filter (T.binPaid activity weight j)).length ≤
      C*((List.range T.rowCount).filter (fun r => decide (j≤weight r))).length +
      C*Trace.binResources (L.streams.map Trace.farCount) j) :
    (T.slots.filter (fun e => decide (weight e.row≤K))).length ≤
      67*(651^(2*Trace.logStar (Trace.logStar K))*((4+2*C)*trueSize T L)) := by
  have budget := T.dyadic_paid_cells activity weight (L.streams.map Trace.farCount) C bin
  have cost := T.growth_failure_transport weight activity dom
  have far := T.unmatched_accounting L
  have work := tower_logstar_contacts T L weight K
  have volume : T.rowCount+((List.range T.rowCount).map weight).sum+(L.streams.map Trace.farCount).sum ≤
      trueSize T L+trueSize T L := by unfold trueSize; omega
  have scale := Nat.mul_le_mul_left C volume
  rw [Nat.mul_add C (trueSize T L) (trueSize T L)] at scale
  have clean : trueSize T L+(T.growthFailures weight).length≤(4+2*C)*trueSize T L := by
    rw [Nat.add_mul,Nat.mul_assoc]
    unfold trueSize at scale ⊢
    unfold Trace.boundary at cost
    omega
  exact Nat.le_trans work (Nat.mul_le_mul_left 67 (Nat.mul_le_mul_left _ clean))

end DequeRankStep
