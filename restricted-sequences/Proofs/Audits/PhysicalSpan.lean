import Geometry.TemporalTransport
import Audits.Span

/-! Integer rank-span averaging on the actual finite lists produced by the
temporal P and S transports. The only quantitative input beyond the physical
trace interface is the number of genuine arcs whose assigned rank decreases. -/

namespace DequeTransport.Trace

def positiveSpan (T : Trace) (rank : Nat→Nat) (s : Slot) : Nat :=
  rank s.row - rank (((T.previous s).map Slot.row).getD 0)

def declines (T : Trace) (rank : Nat→Nat) (s : Slot) : Bool :=
  decide (rank s.row < rank (((T.previous s).map Slot.row).getD 0))

private theorem at_coords (T : Trace) (rank : Nat→Nat) {s : Slot} {i j : Nat}
    (h : T.coords s=some (i,j)) :
    T.positiveSpan rank s=rank j-rank i ∧ T.declines rank s=decide (rank j<rank i) := by
  cases hs : T.previous s with
  | none => simp [coords,hs] at h
  | some e =>
    obtain ⟨hi,hj⟩ : e.row=i ∧ s.row=j := by simpa [coords,hs] using h
    simp [positiveSpan,declines,hs,hi,hj]

private def kept (T : Trace) (rank : Nat→Nat) (t : Triple) : Bool :=
  !(T.declines rank (left t) || T.declines rank (right t))

private def rankedFaces (T : Trace) (rank : Nat→Nat) := T.triangles.filter (T.kept rank)

private def split (T : Trace) (rank : Nat→Nat) (t : Triple) : DequeSpan.Split :=
  let l := T.positiveSpan rank (left t)
  let r := T.positiveSpan rank (right t)
  let w := T.positiveSpan rank (long t)
  ⟨l,r,max (l+r) w,Nat.le_max_left ..⟩

private theorem split_whole (T : Trace) (rank : Nat→Nat) {t : Triple}
    (ht : t∈T.rankedFaces rank) : (T.split rank t).whole=T.positiveSpan rank (long t) := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨inside,keep⟩ := List.mem_filter.mp ht
  obtain ⟨i,j,k,_,_,ha,hb,hc⟩ := T.face_coordinates inside
  obtain ⟨sa,da⟩ := T.at_coords rank ha
  obtain ⟨sb,db⟩ := T.at_coords rank hb
  have sc := (T.at_coords rank hc).1
  simp [kept,left,right,da,db] at keep
  change max (T.positiveSpan rank a+T.positiveSpan rank b) (T.positiveSpan rank c)=T.positiveSpan rank c
  rw [sa,sb,sc]
  apply Nat.max_eq_right
  omega

private theorem port_subset (T : Trace) {port : Triple→Slot}
    (subset : ∀ t∈T.triangles, port t∈T.edges) (p : Triple→Bool) :
    ((T.triangles.filter p).map port) ⊆ T.edges := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact subset _ (List.mem_filter.mp ht).1

private theorem declined_port (T : Trace) (rank : Nat→Nat) (port : Triple→Slot)
    (subset : ∀ t∈T.triangles, port t∈T.edges) (nd : (T.triangles.map port).Nodup) :
    (T.triangles.filter (fun t => T.declines rank (port t))).length ≤
      (T.edges.filter (T.declines rank)).length := by
  let source := T.triangles.filter (fun t => T.declines rank (port t))
  have noDup : (source.map port).Nodup := (List.filter_sublist.map port).nodup nd
  have inclusion : source.map port ⊆ T.edges.filter (T.declines rank) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    obtain ⟨mem,bad⟩ := List.mem_filter.mp ht
    exact List.mem_filter.mpr ⟨subset _ mem,bad⟩
  simpa [source] using noDup.length_le_of_subset inclusion

private theorem keep_count (xs : List α) (a b : α→Bool) : xs.length ≤
    (xs.filter (fun x => !(a x || b x))).length +
    (xs.filter a).length + (xs.filter b).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases ha : a x <;> cases hb : b x <;> simp [List.filter,ha,hb] at * <;> omega

private theorem ranked_count (T : Trace) (rank : Nat→Nat) : T.edges.length ≤
    (T.rankedFaces rank).length + (3*T.boundary + 2*(T.edges.filter (T.declines rank)).length) := by
  obtain ⟨ln,rn,_,all,full⟩ := T.triangle_lists
  have l := T.declined_port rank left (fun t ht => (all t ht).1) ln
  have r := T.declined_port rank right (fun t ht => (all t ht).2.1) rn
  have cut := keep_count T.triangles (fun t => T.declines rank (left t))
      (fun t => T.declines rank (right t))
  change T.triangles.length ≤ (T.rankedFaces rank).length+_+_ at cut
  omega

/-- Complete any duplicate-free ordered sublist by inserting missing names
at the end. The resulting list is a permutation of the whole inventory. -/
private theorem restore (a b : List Slot) (na : a.Nodup) (nb : b.Nodup) (sub : a ⊆ b) :
    ∃ missing, (a++missing).Perm b := by
  let present := fun x => decide (x∈a)
  have same : a.Perm (b.filter present) := by
    apply (List.perm_ext_iff_of_nodup na (nb.filter present)).2
    intro x
    simp [present]
    exact fun h => sub h
  exact ⟨_,(same.append_right _).trans (List.filter_append_perm present b)⟩

private theorem restore_port (T : Trace) (rank : Nat→Nat) (port : Triple→Slot)
    (subset : ∀ t∈T.triangles, port t∈T.edges) (nd : (T.triangles.map port).Nodup) :
    ∃ miss : List Nat,
      (((T.rankedFaces rank).map (fun t => T.positiveSpan rank (port t))) ++ miss).Perm
        (T.edges.map (T.positiveSpan rank)) ∧
      miss.length ≤ 3*T.boundary + 2*(T.edges.filter (T.declines rank)).length := by
  let xs := (T.rankedFaces rank).map port
  have noDup : xs.Nodup := (List.filter_sublist.map port).nodup nd
  obtain ⟨extra,restoreP⟩ := restore xs T.edges noDup T.nodup_edges (T.port_subset subset _)
  refine ⟨extra.map (T.positiveSpan rank),?_,?_⟩
  · simpa [xs,List.map_append,List.map_map,Function.comp_def] using restoreP.map (T.positiveSpan rank)
  · have len := restoreP.length_eq
    simp only [xs,List.length_append,List.length_map] at len ⊢
    have defic := T.ranked_count rank
    omega

/-- Positive-rank arcs of the genuine P/S transport. Dropping a triangle with
a decreasing short leg costs at most two copies of the physical exception
count. Each retained triangle has exactly additive uncensored spans. -/
theorem capped_positive_arcs (T : Trace) (rank : Nat→Nat) (B : Nat)
    (cap : ∀ a∈T.edges, T.positiveSpan rank a≤B) :
    (T.edges.filter (fun a => decide (0<T.positiveSpan rank a))).length ≤
      (3*T.boundary + 2*(T.edges.filter (T.declines rank)).length)*(2*DequeSpan.bits B+1) := by
  let faces := T.rankedFaces rank
  let all := T.edges.map (T.positiveSpan rank)
  let pieces := faces.map (T.split rank)
  obtain ⟨ln,rn,wn,subs,_⟩ := T.triangle_lists
  obtain ⟨lo,lp,lb⟩ := T.restore_port rank left (fun t h => (subs t h).1) ln
  obtain ⟨ro,rp,rb⟩ := T.restore_port rank right (fun t h => (subs t h).2.1) rn
  obtain ⟨wo,wp,wb⟩ := T.restore_port rank long (fun t h => (subs t h).2.2) wn
  have leftP : (pieces.map DequeSpan.Split.left++lo).Perm all := by
    simpa [pieces,faces,all,split,List.map_map,Function.comp_def] using lp
  have rightP : (pieces.map DequeSpan.Split.right++ro).Perm all := by
    simpa [pieces,faces,all,split,List.map_map,Function.comp_def] using rp
  have exactWhole : pieces.map DequeSpan.Split.whole =
      faces.map (fun t => T.positiveSpan rank (long t)) := by
    simp only [pieces,List.map_map]
    exact List.map_congr_left (fun _ mem => T.split_whole rank mem)
  have wholeP : (pieces.map DequeSpan.Split.whole++wo).Perm all := by simpa only [exactWhole] using wp
  have allCap : ∀ v∈all, v≤B := by
    intro v hv; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv; exact cap _ hs
  have res := DequeSpan.capped_budget pieces lo ro wo leftP rightP wholeP B _ allCap lb rb wb
  simpa [all,List.filter_map,Function.comp_def] using res

/-- The geometric rank-growth argument supplies a Boolean exceptional set. On
every other represented arc ranks are nondecreasing, and on arcs entering the
rows of interest they increase strictly. Thus this statement counts all
actual contacts of the selected rows, including first and terminal contacts. -/
theorem selected_physical_contacts (T : Trace) (L : T.Ledger) (rank : Nat→Nat) (B : Nat)
    (selected : Nat→Bool) (exceptional : Slot→Bool)
    (cap : ∀ a∈T.edges, T.positiveSpan rank a≤B)
    (decline_bad : ∀ a∈T.edges, T.declines rank a → exceptional a)
    (advances : ∀ a∈T.edges, selected a.row → exceptional a=false → 0<T.positiveSpan rank a) :
    (T.slots.filter (fun a => selected a.row)).length ≤
      T.rowCount + L.streams.length + (L.streams.map farCount).sum + (T.edges.filter exceptional).length +
      (3*(2*T.rowCount + L.streams.length + (L.streams.map farCount).sum) +
       2*(T.edges.filter exceptional).length)*(2*DequeSpan.bits B+1) := by
  let chosen := fun a : Slot => selected a.row
  have declSub : T.edges.filter (T.declines rank) ⊆ T.edges.filter exceptional := by
    intro a h
    obtain ⟨mem,bad⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨mem,decline_bad _ mem bad⟩
  have badCount := List.Nodup.length_le_of_subset (T.nodup_edges.filter _) declSub
  have cov := T.true_contact_coverage L
  have ub := T.unmatched_accounting L
  have eSub : T.edges ⊆ T.slots := by
    intro a it; exact (T.mem_slots _).2 ((T.mem_edges _).1 it).1
  obtain ⟨extra,p⟩ := restore T.edges T.slots T.nodup_edges T.nodup_slots eSub
  have allCount := p.length_eq
  simp only [List.length_append] at allCount
  have selCount := (p.filter chosen).length_eq
  simp only [List.filter_append,List.length_append] at selCount
  have exBound := List.length_filter_le chosen extra
  have hitsSub : T.edges.filter chosen ⊆
      T.edges.filter (fun a => decide (0<T.positiveSpan rank a)) ++ T.edges.filter exceptional := by
    intro a h
    obtain ⟨mem,sel⟩ := List.mem_filter.mp h
    cases bad : exceptional a with
    | false => exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem,by simp [advances _ mem sel bad]⟩)
    | true => exact List.mem_append_right _ (List.mem_filter.mpr ⟨mem,bad⟩)
  have short := List.Nodup.length_le_of_subset (T.nodup_edges.filter chosen) hitsSub
  simp only [List.length_append] at short
  have positive := T.capped_positive_arcs rank B cap
  have amplitude : 3*T.boundary + 2*(T.edges.filter (T.declines rank)).length ≤
      3*(2*T.rowCount+L.streams.length+(L.streams.map farCount).sum)+2*(T.edges.filter exceptional).length := by
    unfold boundary
    omega
  have product := Nat.le_trans positive (Nat.mul_le_mul_right (2*DequeSpan.bits B+1) amplitude)
  change (T.slots.filter chosen).length ≤ _
  omega

private theorem log_smaller {n : Nat} (h : 2≤n) : n.log2<n :=
  (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self

/-- Number of iterations of the floor of binary logarithm to reach 0 or 1. -/
def logStar (n : Nat) : Nat :=
  if h : 2≤n then 1+logStar (n.log2) else 0
termination_by n
decreasing_by exact log_smaller h

theorem logStar_mono {a b : Nat} (h : a≤b) : logStar a≤logStar b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases ha : 2≤a
    · have hb : 2≤b := by omega
      have smaller := log_smaller hb
      have cmp : a.log2≤b.log2 :=
        (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) h)
      have inside := ih b.log2 smaller cmp
      rw [logStar.eq_def a,logStar.eq_def b]
      simp only [ha,hb,↓reduceDIte]
      omega
    · rw [logStar.eq_def a]
      simp only [ha,↓reduceDIte]
      omega

theorem logStar_jump {a b : Nat} (h : 2^a<b) : logStar a<logStar b := by
  have hb : 2≤b := by have q := Nat.two_pow_pos a; omega
  have cmp := (Nat.le_log2 (n:=b) (by omega)).2 (Nat.le_of_lt h)
  have ranks := logStar_mono cmp
  rw [logStar.eq_def b]
  simp only [hb,↓reduceDIte]
  omega

def growthFailures (T : Trace) (weight : Nat→Nat) := T.edges.filter (fun a =>
  decide (weight a.row ≤ 2 ^ weight (((T.previous a).map Slot.row).getD 0)))

/-- The closed form specialization uses only the actual number of failed
exponential-growth arcs. No independently postulated potential, rank cap or
strict-progress predicate appears in its input. -/
theorem tower_selected_contacts (T : Trace) (L : T.Ledger) (weight : Nat→Nat) (K : Nat) :
    (T.slots.filter (fun s => decide (weight s.row≤K))).length ≤
      T.rowCount + L.streams.length + (L.streams.map farCount).sum + (T.growthFailures weight).length +
      (3*(2*T.rowCount + L.streams.length + (L.streams.map farCount).sum) +
       2*(T.growthFailures weight).length)*(2*DequeSpan.bits (logStar K)+1) := by
  let rank := fun i => min (logStar (weight i)) (logStar K)
  unfold growthFailures
  apply T.selected_physical_contacts L rank (logStar K) (fun x => decide (weight x≤K))
    (fun a => decide (weight a.row ≤ 2 ^ weight (((T.previous a).map Slot.row).getD 0)))
  · intro a _
    have cap := Nat.min_le_right (logStar (weight a.row)) (logStar K)
    dsimp [positiveSpan,rank]
    omega
  · intro a _ desc
    simp only [declines,decide_eq_true_eq,rank] at desc ⊢
    apply Nat.le_of_not_gt
    intro h
    have gt := logStar_jump h
    omega
  · intro a _ low ordinary
    simp only [decide_eq_true_eq] at low
    simp only [decide_eq_false_iff_not] at ordinary
    have gt := logStar_jump (Nat.lt_of_not_ge ordinary)
    have below := logStar_mono low
    dsimp [positiveSpan,rank]
    omega

private theorem image_count (xs : List Slot) (f : Slot→Option Slot) (bad weak : Slot→Bool)
    (imp : ∀ a∈xs, ∀ b, f a=some b → bad b → weak a) :
    ((xs.filterMap f).filter bad).length ≤ (xs.filter weak).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have inductBound := ih (fun a ha => imp a (List.mem_cons_of_mem _ ha))
    cases h : f x with
    | none => cases q : weak x <;> simp [List.filterMap,List.filter,h,q] <;> omega
    | some b =>
      cases q : bad b with
      | false => cases q' : weak x <;> simp [List.filterMap,List.filter,h,q,q'] <;> omega
      | true =>
        have q' := imp x List.mem_cons_self b h q
        simp [List.filterMap,List.filter,h,q,q']
        omega

theorem growth_failure_transport (T : Trace) (weight activity : Nat→Nat)
    (dom : ∀ e∈T.edges, activity (T.key e)≤weight (T.release (T.key e))) :
    (T.growthFailures weight).length ≤ T.boundary +
      (T.edges.filter (fun e => decide (activity (T.key e)≤2^weight e.row))).length := by
  let bad := fun b : Slot => decide (weight b.row ≤ 2 ^ weight (((T.previous b).map Slot.row).getD 0))
  let weak := fun e : Slot => decide (activity (T.key e) ≤ 2^weight e.row)
  let images := T.edges.filterMap T.P
  have uniq : images.Nodup := by
    apply List.Pairwise.filterMap _ _ T.nodup_edges
    intro a a' ne b p b' q same
    subst b'
    exact ne (T.jump_injective p q)
  have sub : images ⊆ T.edges := by
    intro b hb; obtain ⟨a,_,h⟩ := List.mem_filterMap.mp hb
    exact (T.mem_edges _).2 (T.jump_properties h).1
  obtain ⟨miss,perm⟩ := restore images T.edges uniq T.nodup_edges sub
  have missing := T.failed_jump_bound 1 (by decide)
  have vals : T.edges.length = images.length + (T.edges.filter (fun e => (T.P e).isNone)).length := by
    suffices ∀ xs : List Slot, xs.length=(xs.filterMap T.P).length+(xs.filter (fun e => (T.P e).isNone)).length from this T.edges
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih => cases h : T.P x <;> simp [List.filterMap,List.filter,h,ih] <;> omega
  have missCount := perm.length_eq
  simp only [List.length_append] at missCount
  have total := (perm.filter bad).length_eq
  simp only [List.filter_append,List.length_append] at total
  have missBad := List.length_filter_le bad miss
  have matchedBound := image_count T.edges T.P bad weak (by
    intro e he b h badB
    obtain ⟨_,prior,_,_,_⟩ := T.jump_properties h
    have br := T.p_head h
    have paid := dom e he
    simp only [bad,prior,Option.map_some,Option.getD_some,Slot.after,decide_eq_true_eq] at badB
    rw [br] at badB
    exact decide_eq_true (Nat.le_trans paid badB))
  change (T.edges.filter bad).length ≤ T.boundary+(T.edges.filter weak).length
  change (images.filter bad).length ≤ (T.edges.filter weak).length at matchedBound
  change (T.edges.filter (fun e => (T.P e).isNone)).length ≤ T.boundary at missing
  omega

end DequeTransport.Trace
