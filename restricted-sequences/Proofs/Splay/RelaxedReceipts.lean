import Splay.RelaxedHistory
import Splay.ActualLag

namespace DequeSplay.Relaxed
open Forest
variable {κ : Nat} {L : List (Nat×Nat)}
namespace Step
theorem departure {t a op b x} (s : Step κ t a op L b) (m : x∈a.labels) (gone : x∉b.labels) :
    op=.pop x := by
  cases s with
  | push | pushMax => simp [one,labels,m] at gone
  | shift => exact (gone (by simpa [one,labels,List.append_assoc] using m)).elim
  | pop => simp [labels] at m gone; grind

theorem keep_edge {t a op b p z} (s : Step κ t a op L b) (m : (p,z)∈a.edges) (early : t<p)
    (no : ¬op.Far z) : (p,z)∈b.edges := by
  cases s with
  | push | pushMax => simp [one,edges,m]
  | shift pre kids Y u y =>
    have ne : y≠z := fun h=>no (.inl (congrArg Op.shift h))
    simp only [edges_append,one,edges,roots_append,roots,List.map_append,List.map_cons,List.map_nil,
      List.append_nil,List.mem_append,List.mem_cons,Prod.mk.injEq] at m ⊢
    grind
  | pop kids rest _ =>
    simp only [edges,List.mem_append,List.mem_map,Prod.mk.injEq] at m
    simp only [edges_append,List.mem_append,SpineMatch.edges_after]
    grind

theorem pop_releases {t a b p z} (s : Step κ t a (.pop p) L b) (o : a.Ordered)
    (m : (p,z)∈a.edges) : z∈b.roots := by
  obtain ⟨eq,kids,rest,rfl,rfl,_,_⟩ := s.next_pop
  obtain ⟨K,own,child⟩ := edge_owner m
  have same := has_unique o own (show (cons p kids rest.before).Has p kids by simp)
  subst K; simp [child]

theorem edge_intro {t a b o c z} (e : Step κ t a o L b) (live : c∈a.labels)
    (old : (c,z)∉a.edges) (new : (c,z)∈b.edges) :
    (c,z)∈L := by
  cases e with
  | push x s late small =>
    have ne : x≠c:=Nat.ne_of_lt (small c live)
    simp only [one,edges,List.append_nil,List.mem_append,List.mem_map,Prod.mk.injEq] at new
    grind
  | pushMax =>
    simp [one,edges,roots,old] at new
  | shift pre kids Y p y =>
    simp only [edges_append,one,edges,roots_append,roots,List.map_append,List.map_cons,List.map_nil,
      List.append_nil,List.mem_append,List.mem_cons,Prod.mk.injEq] at new old
    grind
  | pop kids rest _ =>
    simp only [edges_append,List.mem_append,SpineMatch.edges_after] at new
    simp only [edges,List.mem_append,not_or] at old
    grind

end Step
namespace Trace
structure Receipt (H : Trace κ) where
  donor : Nat
  target : Nat
  acquire : Nat
  date : Nat
  valid : donor<H.n
  before : acquire<donor
  pair : H.Capture acquire donor target
  tagOnCapture : H.Tag acquire target date
  released : target∈(H.atTime (donor+1)).roots
  tagOnRelease : H.Tag (donor+1) target date

theorem Receipt.target_after {H : Trace κ} (z : H.Receipt) : z.donor<z.target :=
  (H.capture_path z.pair).interior (H.ordered _ (by have := z.before; have := z.valid; omega)) |>.2.2.1

theorem Receipt.far {H : Trace κ} (z : H.Receipt) : (H.op z.date).Far z.target := by
  obtain ⟨pr,xr,lt,_⟩ := (H.capture_path z.pair).interior
    (H.ordered z.acquire (by have := z.before; have := z.valid; omega))
  obtain ⟨a,tag⟩ := H.tag_exists (by have := z.before; have := z.valid; omega) (root_mem pr)
  exact (H.increasing_tags (by have := z.before; have := z.valid; omega)
    lt pr xr tag z.tagOnCapture).2

/-- A later event on y before an unchanged root x is seen forces x<y
whenever y is still alive at that later visit. -/
theorem below_later_tag (H : Trace κ) {t x f y g} (valid : t ≤ H.n)
    (tag : H.Tag t x f) (fg : f<g) (gt : g<t) (ey : (H.op g).Root y)
    (early : t ≤ y) (visible : x∈(H.atTime t).roots) : x<y := by
  rcases Nat.lt_trichotomy x y with h|eq|yx
  · exact h
  · subst y; exact (tag.2.2 g fg gt ey).elim
  · have gy := (H.step g (by omega)).root_after ey
    obtain ⟨u,lo,hi,far⟩ := H.global_witness (by omega : g+1 ≤ t) valid gy early yx visible
    exact (tag.2.2 u (by omega) hi (.inr far)).elim

theorem exact_death (H : Trace κ) {t x} (valid : t ≤ H.n) (key : x∈(H.atTime t).labels) :
    x<H.n ∧ H.op x=.pop x := by
  have future := H.live_before_death valid key
  have endLt : x<H.n := by
    apply Nat.lt_of_not_ge; intro late
    have atEnd := H.survives_until valid (by omega) key late
    simp [H.finish,labels] at atEnd
  refine ⟨endLt,(H.step x endLt).departure (H.survives_until future (by omega) key (by omega)) ?_⟩
  intro live
  have := H.live_before_death (by omega : x+1 ≤ H.n) live
  omega


theorem capture_installs (H : Trace κ) {v p z} (valid : v<H.n) (h : H.Capture v p z) :
    H.op v=.pop v ∧ (p,z)∈(H.atTime (v+1)).edges := by
  have step:=H.step v valid
  change (p,z)∈H.pairs v at h
  generalize a : H.atTime v=A at *
  generalize b : H.atTime (v+1)=B at *
  generalize o : H.op v=O at *
  generalize l : H.pairs v=M at *
  cases step with
  | push | pushMax | shift => simp at h
  | pop kids m bound => exact ⟨rfl,by simp [m.edges_after,h]⟩

theorem capture_donor_unique (H : Trace κ) {v p q z} (valid : v<H.n)
    (a : H.Capture v p z) (b : H.Capture v q z) : p=q := by
  have pa:=H.capture_path a
  have pb:=H.capture_path b
  obtain ⟨pRoot,_,pz,_⟩:=pa.interior (H.ordered v valid.le)
  obtain ⟨qRoot,_,qz,_⟩:=pb.interior (H.ordered v valid.le)
  rcases Nat.lt_trichotomy p q with lt|eq|gt
  · exact (H.consecutive_seals pa le_rfl valid.le (H.live_before_death valid.le (root_mem pRoot)) lt qz qRoot).elim
  · exact eq
  · exact (H.consecutive_seals pb le_rfl valid.le (H.live_before_death valid.le (root_mem qRoot)) gt pz pRoot).elim
theorem clean_receipt (H : Trace κ) {v p z} (valid : v<H.n) (pair : H.Capture v p z)
    (clean : ∀t, v<t → t<p → ¬(H.op t).Far z) :
    ∃e : H.Receipt, e.donor=p ∧ e.target=z ∧ e.acquire=v := by
  obtain ⟨source,edge⟩ := H.capture_installs valid pair
  have lives := (H.atTime (v+1)).edge_labels edge
  have late := H.live_before_death (by omega) lives.1
  obtain ⟨endP,retired⟩ := H.exact_death (by omega) lives.1
  obtain ⟨pr,zr,lt,_⟩ := (H.capture_path pair).interior (H.ordered v (by omega))
  obtain ⟨f,tag⟩ := H.tag_exists (by omega) (root_mem zr)
  have endEdge : (p,z)∈(H.atTime p).edges :=
    interval_induction (P:=fun t=>(p,z)∈(H.atTime t).edges) late edge
      (fun t lo hi m=>(H.step t (by omega)).keep_edge m hi (clean t (by omega) hi))
  have endStep := H.step p endP
  rw [retired] at endStep
  have activated := endStep.pop_releases (H.ordered p (by omega)) endEdge
  have original := tag
  obtain ⟨fv,ef,no⟩ := tag
  have finalTag : H.Tag (p+1) z f := by
    refine ⟨by omega,ef,?_⟩
    intro u fu up root
    rcases Nat.lt_trichotomy u v with earlier|rfl|later
    · exact no u fu earlier root
    · simp [source,Op.Root,Op.Far] at root
    · rcases Nat.lt_or_ge u p with before|last
      · rcases root with born|far
        · have s := H.step u (by omega)
          have present := H.survives_until (by omega : v ≤ u) (by omega) (root_mem zr) (by omega)
          exact (s.born (Or.inl born)).2.1 present
        · exact clean u later before far
      · have eq : u=p := by omega
        simp [eq,retired,Op.Root,Op.Far] at root
  exact ⟨⟨p,z,v,f,endP,by omega,pair,original,activated,finalTag⟩,rfl,rfl,rfl⟩

def FirstFar (H : Trace κ) (v p z f : Nat) : Prop :=
  v<f ∧ f<p ∧ (H.op f).Far z ∧ ∀t, v<t → t<f → ¬(H.op t).Far z

theorem firstFar_exists (H : Trace κ) {v p z} (h : ∃f, v<f ∧ f<p ∧ (H.op f).Far z) :
    ∃f, H.FirstFar v p z f := by
  obtain ⟨f,hf⟩ := h
  induction f using Nat.strongRecOn with
  | ind f ih =>
    by_cases earlier : ∃t, v<t ∧ t<f ∧ (H.op t).Far z
    · obtain ⟨t,lo,hi,hit⟩ := earlier
      exact ih t hi ⟨lo,Nat.lt_trans hi hf.2.1,hit⟩
    · exact ⟨f,hf.1,hf.2.1,hf.2.2,fun t lo hi hit=>earlier ⟨t,lo,hi,hit⟩⟩

theorem far_before_recapture (H : Trace κ) {v w p q z} (vv : v<H.n) (wv : w<H.n)
    (a : H.Capture v p z) (b : H.Capture w q z) (ord : v<w) (overlap : w ≤ p) :
    ∃f, v<f ∧ f<w ∧ (H.op f).Far z := by
  apply Classical.byContradiction; intro none
  have edge := (H.capture_installs vv a).2
  have edgeW := interval_induction (P:=fun t=>(p,z)∈(H.atTime t).edges)
    (by omega : v+1 ≤ w) edge (fun t lo hi m=>
      (H.step t (by omega)).keep_edge m (by omega) (fun h=>none ⟨t,by omega,hi,h⟩))
  obtain ⟨K,own,child⟩ := edge_owner edgeW
  have roots := (H.capture_path b).interior (H.ordered w (by omega))
  exact root_not_below (H.ordered w (by omega)) own (root_mem child) roots.2.1

theorem firstFar_unique (H : Trace κ) {v w p q z y f} (vv : v<H.n) (wv : w<H.n)
    (captureA : H.Capture v p z) (captureB : H.Capture w q y)
    (firstA : H.FirstFar v p z f) (firstB : H.FirstFar w q y f) :
    v=w ∧ p=q ∧ z=y := by
  have same : z=y := by
    have a := firstA.2.2.1; have b := firstB.2.2.1
    rcases a with h|h <;> rw [h] at b <;> simpa [Op.Far] using b
  subst y
  have rule : ∀{u w a b}, u<H.n → w<H.n → H.Capture u a z → H.Capture w b z →
      H.FirstFar u a z f → H.FirstFar w b z f → ¬u<w := by
    intro u w a b vu vw aa bb fa fb lt
    obtain ⟨g,low,hi,gfar⟩ := H.far_before_recapture vu vw aa bb lt
      (show w ≤ a by have := fb.1; have := fa.2.1; omega)
    exact fa.2.2.2 g low (by have := fb.1; omega) gfar
  have nw := rule vv wv captureA captureB firstA firstB
  have nv := rule wv vv captureB captureA firstB firstA
  have sameRow : v=w := by omega
  subst w
  exact ⟨rfl,H.capture_donor_unique vv captureA captureB,rfl⟩

theorem neighbor_child (H : Trace κ) {v t c z y}
    (first : (H.atTime v).Consecutive c z) (last : (H.atTime t).Consecutive c y)
    (vt : v ≤ t) (endTime : t ≤ H.n) (zy : z<y) : (c,z)∈(H.atTime t).edges := by
  have ord:=H.ordered t endTime
  obtain ⟨vc,vz,cz,K,own,outside,inner⟩:=first.interior (H.ordered v (by omega))
  obtain ⟨tc,_,_,X,endOwn,_,cover⟩:=last.interior ord
  have early:=H.live_before_death endTime (root_mem tc)
  have liveZ:=H.survives_until vt endTime (root_mem vz) (by omega)
  have inside:=cover z liveZ cz zy
  have startPrefix : (H.atTime v).Prefix c K:=⟨.nil,by simpa using own⟩
  obtain ⟨rem,kept⟩:=H.protected_until vt endTime early cz startPrefix (root_mem vz) outside
  have eq:=has_unique ord endOwn kept
  subst X
  have tail : z∈rem.labels := by simpa [outside] using inside
  cases rem with
  | nil => simp [labels] at tail
  | cons b B rest =>
    have hb : b∈(cons b B rest).labels:=by simp [labels]
    obtain ⟨children,after⟩:=ordered_child ord kept
    have low:=after b (by simp [hb])
    simp only [Forest.Ordered,labels_append] at children
    obtain ⟨_,restOrd,separate⟩:=List.pairwise_append.mp children
    have le : b ≤ z := by
      rcases List.mem_cons.mp tail with rfl|other
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp restOrd).1 z other)
    have equal : b=z := by
      apply Nat.le_antisymm le
      apply Nat.le_of_not_gt
      intro lt
      have now : b∈(H.atTime t).labels:=has_descendant kept (by simp [hb])
      have before:=H.between_cut vt endTime early low lt (root_mem vc) (root_mem vz) now
      have earlier:=inner b before low lt
      exact Nat.lt_irrefl _ (separate b earlier b hb)
    subst b
    exact child_edge kept (by simp [roots])

private theorem last_start (P : Nat→Prop) {v t : Nat} (vt : v ≤ t) (early : ¬P v) (late : P t) :
    ∃u,v ≤ u ∧ u<t ∧ ¬P u ∧ ∀s,u<s→s ≤ t→P s := by
  induction t with
  | zero =>
    have e : v=0:=by omega
    exact (early (by simpa [e] using late)).elim
  | succ t ih =>
    have atMost : v ≤ t := by
      apply Nat.le_of_not_gt;intro gt
      have eq:v=t+1:=by omega
      exact early (eq ▸ late)
    by_cases prior : P t
    · obtain ⟨u,vu,ut,absent,positive⟩:=ih atMost prior
      refine ⟨u,vu,by omega,absent,?_⟩
      intro s us st
      by_cases st' : s ≤ t
      · exact positive s us st'
      · have eq:s=t+1:=by omega
        simpa [eq] using late
    · refine ⟨t,atMost,Nat.lt_succ_self _,prior,?_⟩
      intro s st hi
      have eq:s=t+1:=by omega
      simpa [eq] using late

theorem neighbor_durable (H : Trace κ) {v t c z y}
    (first : (H.atTime v).Consecutive c z) (last : (H.atTime t).Consecutive c y)
    (vt : v ≤ t) (endTime : t ≤ H.n) (zy : z<y) :
    ∃e : H.Receipt,e.donor=c ∧ e.target=z ∧ v ≤ e.acquire ∧ e.acquire<t := by
  have ord:=H.ordered t endTime
  obtain ⟨vc,vz,cz,_⟩:=first.interior (H.ordered v (by omega))
  obtain ⟨tc,_,_,_⟩:=last.interior ord
  have early:=H.live_before_death endTime (root_mem tc)
  obtain ⟨cEnd,_⟩:=H.exact_death endTime (root_mem tc)
  have initial : (c,z)∉(H.atTime v).edges:=fun edge=>edge_hidden (H.ordered v (by omega)) edge vz
  obtain ⟨u,vu,ut,missing,seen⟩:=last_start (fun q=>(c,z)∈(H.atTime q).edges) vt initial
    (H.neighbor_child first last vt endTime zy)
  have step:=H.step u (by omega)
  have present:=H.survives_until vu (by omega) (root_mem vc) (by omega)
  have new:=step.edge_intro present missing (seen (u+1) (by omega) (by omega))
  change H.Capture u c z at new
  have clean : ∀s,u<s→s<c→¬(H.op s).Far z := by
    intro s us sc far
    have root:=((H.step s (by omega)).root_after (.inr far)).visible
    by_cases before : s<t
    · exact edge_hidden (H.ordered (s+1) (by omega)) (seen (s+1) (by omega) (by omega)) root
    · exact H.consecutive_seals last (by omega : t ≤ s+1) (by omega) (by omega) cz zy root
  obtain ⟨e,don,targ,acq⟩:=H.clean_receipt (by omega) new clean
  exact ⟨e,don,targ,by omega,by omega⟩

noncomputable def farTimes (H : Trace κ) (x : Nat) : List Nat := by
  classical exact (List.range H.n).filter (fun t=>decide ((H.op t).Far x))

theorem mem_farTimes {H : Trace κ} {x t} : t∈H.farTimes x ↔ t<H.n ∧ (H.op t).Far x := by
  classical simp [farTimes]

theorem Receipt.global_on_date {H : Trace κ} (e : H.Receipt) :
    (H.atTime (e.date+1)).Global e.target :=
  (H.step e.date (by have := e.tagOnCapture.1; have := e.before; have := e.valid; omega)).root_after
    e.tagOnCapture.2.1

namespace Receipt
variable {H : Trace κ}

def residentAt (e : H.Receipt) (t : Nat) : Prop :=
  e.donor<t ∧ t ≤ H.n ∧ ∀s, e.donor<s → s<t →
    ¬(H.op s).Far e.target ∧ ∀q, ¬H.Capture s q e.target

theorem edge_through (e : H.Receipt) {t : Nat} (started : e.acquire<t) (held : t ≤ e.donor) :
    (e.donor,e.target)∈(H.atTime t).edges := by
  have before := e.before
  have valid := e.valid
  have date := e.tagOnCapture.1
  have no := e.tagOnRelease.2.2
  have first := (H.capture_installs (by omega) e.pair).2
  exact interval_induction (P:=fun u=>(e.donor,e.target)∈(H.atTime u).edges)
    (by omega : e.acquire+1 ≤ t) first (fun u lo hi eg=>
      (H.step u (by omega)).keep_edge eg (by omega)
        (fun hit=>no _ (by omega) (by omega) (.inr hit)))

theorem hidden_while_held (e : H.Receipt) {t} (early : e.acquire<t) (late : t ≤ e.donor) :
    e.target∉(H.atTime t).roots := by
  obtain ⟨C,own,m⟩ := edge_owner (e.edge_through early late)
  apply root_not_below (H.ordered t (by have := e.valid; omega)) own (root_mem m)

theorem next_acquisition (a b : H.Receipt) (target : a.target=b.target) (lt : a.donor<b.donor) :
    a.donor<b.acquire := by
  have av := a.valid
  have bv := b.valid
  have earlyA := a.before
  have earlyB := b.before
  have atA := ((H.capture_path a.pair).interior (H.ordered _ (by omega))).2.1
  have atB := ((H.capture_path b.pair).interior (H.ordered _ (by omega))).2.1
  rcases Nat.lt_trichotomy a.acquire b.acquire with ab|eq|ba
  · exact Nat.lt_of_not_ge (fun overlap=> a.hidden_while_held ab overlap (target ▸ atB))
  · have pairB : H.Capture a.acquire b.donor a.target := by simpa [eq,target] using b.pair
    have same := H.capture_donor_unique (by omega) a.pair pairB
    omega
  · exact (b.hidden_while_held ba (by omega) (target ▸ atA)).elim

/-- One closed operation-date cut has at most one donor storing any target.
In particular, an acquisition exactly at the slab end needs no second choice. -/
theorem donor_at_cut (a b : H.Receipt) {cut} (target : a.target=b.target)
    (al : a.acquire ≤ cut) (ar : cut ≤ a.donor) (bl : b.acquire ≤ cut) (br : cut ≤ b.donor) :
    a.donor=b.donor := by
  rcases Nat.lt_trichotomy a.donor b.donor with lt|eq|lt
  · have := a.next_acquisition b target lt; omega
  · exact eq
  · have := b.next_acquisition a target.symm lt; omega

theorem resident_before (e : H.Receipt) {s t : Nat} (r : e.residentAt t)
    (old : e.donor<s) (st : s ≤ t) : e.residentAt s := by
  obtain ⟨_,val,no⟩ := r
  exact ⟨old,by omega,fun u lo hi=>no u lo (by omega)⟩

theorem resident_back_to_root (e : H.Receipt) {s t : Nat} (r : e.residentAt t)
    (st : s ≤ t) (a : e.acquire<s) (root : e.target∈(H.atTime s).roots) :
    e.residentAt s := by
  exact e.resident_before r (Nat.lt_of_not_ge (fun hold=>e.hidden_while_held a hold root)) st

theorem resident_donor_unique (a b : H.Receipt) {t}
    (target : a.target=b.target) (ar : a.residentAt t) (br : b.residentAt t) :
    a.donor=b.donor := by
  have small (x y : H.Receipt) (same : x.target=y.target) (r : x.residentAt t)
      (before : y.donor<t) : ¬x.donor<y.donor := by
    intro lt
    have when := x.next_acquisition y same lt
    have yA := y.before
    exact (r.2.2 y.acquire when (by omega)).2 y.donor (by simpa [same] using y.pair)
  have := small a b target ar br.1
  have := small b a target.symm br ar.1
  omega

/-- In the early-cut alternative for the first ever c,z encounter, every
bilateral threshold uses the same actual old donor. -/
theorem first_cut_donor_unique (a b : H.Receipt) {u v t : Nat}
    (target : a.target=b.target) (ar : a.residentAt u) (br : b.residentAt v)
    (au : t ≤ u) (bv : t ≤ v) (ao : a.acquire<t) (bo : b.acquire<t)
    (root : a.target∈(H.atTime t).roots) : a.donor=b.donor :=
  a.resident_donor_unique b target (a.resident_back_to_root ar au ao root)
    (b.resident_back_to_root br bv bo (target ▸ root))

theorem capture_order_same_donor (a b : H.Receipt) (owner : a.donor=b.donor)
    (keys : a.target<b.target) : a.acquire<b.acquire := by
  have va := a.valid; have vb := b.valid
  have beforeA := a.before; have beforeB := b.before
  have above := a.target_after
  have visible := ((H.capture_path a.pair).interior (H.ordered _ (by omega))).2.1
  exact Nat.lt_of_not_ge (fun bad=>H.capture_seals b.pair bad (by omega) (by omega)
    (by omega) keys visible)

theorem resident_tag (e : H.Receipt) {t} (res : e.residentAt t)
    (live : e.target∈(H.atTime t).labels) : H.Tag t e.target e.date := by
  have val := res.2.1
  have stop := H.live_before_death val live
  have lo := e.tagOnRelease.1
  have past := e.tagOnRelease.2.2
  refine ⟨by have := res.1; omega,e.tagOnRelease.2.1,?_⟩
  intro s fs st event
  by_cases old : s ≤ e.donor
  · exact past _ fs (by omega) event
  · rcases event with born|far
    · have atS := H.survives_until (by omega : e.donor+1 ≤ s) (by omega)
        (root_mem e.released) (by omega)
      exact ((H.step s (by omega)).born (Or.inl born)).2.1 atS
    · exact (res.2.2 s (by omega) st).1 far

theorem same_pair (a b : H.Receipt) (owner : a.donor=b.donor) (name : a.target=b.target) : a=b := by
  have va := a.valid; have vb := b.valid
  have ba := a.before; have bb := b.before
  have ar := ((H.capture_path a.pair).interior (H.ordered _ (by omega))).2.1
  have br := ((H.capture_path b.pair).interior (H.ordered _ (by omega))).2.1
  have same : a.acquire=b.acquire := by
    rcases Nat.lt_trichotomy a.acquire b.acquire with lt|eq|lt
    · exact (a.hidden_while_held lt (by omega) (name ▸ br)).elim
    · exact eq
    · exact (b.hidden_while_held lt (by omega) (name ▸ ar)).elim
  have tag := H.tag_unique a.tagOnCapture (show H.Tag a.acquire a.target b.date by
    simpa [same,name] using b.tagOnCapture)
  cases a; cases b
  simp_all

end Receipt

abbrev PairCode := Σ _t : ℕ, ℕ × ℕ

def Receipt.pairCode {H : Trace κ} (e : H.Receipt) : PairCode :=
  ⟨e.acquire,(e.donor,e.target)⟩

theorem Receipt.pairCode_inj (H : Trace κ) : Function.Injective (@Receipt.pairCode κ H) := by
  intro a b eq
  have ac : a.acquire=b.acquire := congrArg Sigma.fst eq
  have pr : (a.donor,a.target)=(b.donor,b.target) := congrArg (fun v : PairCode => v.2) eq
  have dt := H.tag_unique a.tagOnCapture (by simpa only [ac,(Prod.mk.inj pr).2] using b.tagOnCapture)
  cases a; cases b
  simp_all

def pairPool (H : Trace κ) := (Finset.range H.n).sigma (fun t => (H.pairs t).toFinset)

theorem Receipt.in_pool {H : Trace κ} (e : H.Receipt) : e.pairCode∈H.pairPool := by
  exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (lt_trans e.before e.valid),
    List.mem_toFinset.mpr e.pair⟩

/-- All possible receipts are genuine captured pairs; their date is forced
by the true tag. No initial maximum name or range on arbitrary future
times is required. -/
noncomputable instance receiptFinite (H : Trace κ) : Fintype H.Receipt := by
  classical
  let embed (e : H.Receipt) : ↥H.pairPool := ⟨e.pairCode,e.in_pool⟩
  exact Fintype.ofInjective embed (fun a b eq => Receipt.pairCode_inj H (congrArg Subtype.val eq))

noncomputable def Receipt.lagRows {H : Trace κ} (e : H.Receipt) : Finset ℕ := by
  classical
  exact (Finset.range H.n).filter (fun u => e.date<u ∧ u<e.acquire ∧ ∃ z,H.Capture u e.donor z)

noncomputable def Receipt.trueLag {H : Trace κ} (e : H.Receipt) := e.lagRows.card

theorem Receipt.lagRows_iff {H : Trace κ} (e : H.Receipt) {u : ℕ} :
    u∈e.lagRows ↔ u<H.n ∧ e.date<u ∧ u<e.acquire ∧ ∃z,H.Capture u e.donor z := by
  classical
  simp [Receipt.lagRows,Finset.mem_filter]


noncomputable abbrev receiptPool (H : Trace κ) : Finset H.Receipt := Finset.univ
end Trace
end DequeSplay.Relaxed
