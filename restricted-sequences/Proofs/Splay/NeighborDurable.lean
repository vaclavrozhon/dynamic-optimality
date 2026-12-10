import Splay.NeighborCalendar
import Splay.CaptureCharge

/-! When the successor of one literal root strictly advances, its former
neighbor is its next durable captured child. No intermediate permanent
receipt on the same donor row can intervene. -/
namespace DequeSplay
open Forest

namespace Forest
theorem ordered_child {f X : Forest} {c : Nat} (o : f.Ordered) (h : f.Has c X) :
    X.Ordered ∧ ∀x∈X.labels,c<x := by
  induction f with
  | nil => simp at h
  | cons p A R ih jh =>
    change (p::(A.labels++R.labels)).Pairwise _ at o
    obtain ⟨minimum,ord⟩:=List.pairwise_cons.mp o
    obtain ⟨left,right,_⟩:=List.pairwise_append.mp ord
    rcases has_cons.mp h with ⟨rfl,rfl⟩|a|b
    · exact ⟨left,fun x m=>minimum x (List.mem_append_left _ m)⟩
    · exact ih left a
    · exact jh right b

theorem child_edge {f K : Forest} {c z : Nat} (h : f.Has c K) (r : z∈K.roots) : (c,z)∈f.edges := by
  induction f with
  | nil => simp at h
  | cons p A R ih jh =>
    rcases has_cons.mp h with ⟨rfl,rfl⟩|a|b
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f:=fun x=>(c,x)) r))
    · exact List.mem_append_left _ (List.mem_append_right _ (ih a))
    · exact List.mem_append_right _ (jh b)

theorem edge_hidden {f : Forest} {c z : Nat} (o : f.Ordered) (m : (c,z)∈f.edges) : z∉f.roots := by
  obtain ⟨K,has,root⟩:=edge_owner m
  exact root_not_below o has (root_mem root)

end Forest
def linkRow (o : Op) (a : Forest) : List (Nat×Nat) :=
  match o,a with | .pop _,.cons _ _ rest=>rest.links | _,_=>[]

namespace Step
theorem edge_intro {t a b o c z} (e : Step t a o b) (live : c∈a.labels)
    (old : (c,z)∉a.edges) (new : (c,z)∈b.edges) :
    (c,z)∈linkRow o a := by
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
  | pop kids rest =>
    simp only [edges_append,List.mem_append,pairOff_edges] at new
    simp only [edges,List.mem_append,not_or] at old
    change (c,z)∈rest.links
    grind

end Step
namespace Trace

/-- At the later observation the former successor is now a literal child.
The old child forest covers every possible smaller intermediate live key. -/
theorem neighbor_child (H : Trace) {v t c z y}
    (first : (H.atTime v).Consecutive c z) (last : (H.atTime t).Consecutive c y)
    (vt : v≤t) (endTime : t≤H.n) (zy : z<y) : (c,z)∈(H.atTime t).edges := by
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
    have le : b≤z := by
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

private theorem last_start (P : Nat→Prop) {v t : Nat} (vt : v≤t) (early : ¬P v) (late : P t) :
    ∃u,v≤u ∧ u<t ∧ ¬P u ∧ ∀s,u<s→s≤t→P s := by
  induction t with
  | zero =>
    have e : v=0:=by omega
    exact (early (by simpa [e] using late)).elim
  | succ t ih =>
    have atMost : v≤t := by
      apply Nat.le_of_not_gt;intro gt
      have eq:v=t+1:=by omega
      exact early (eq ▸ late)
    by_cases prior : P t
    · obtain ⟨u,vu,ut,absent,positive⟩:=ih atMost prior
      refine ⟨u,vu,by omega,absent,?_⟩
      intro s us st
      by_cases st' : s≤t
      · exact positive s us st'
      · have eq:s=t+1:=by omega
        simpa [eq] using late
    · refine ⟨t,atMost,Nat.lt_succ_self _,prior,?_⟩
      intro s st hi
      have eq:s=t+1:=by omega
      simpa [eq] using late

theorem neighbor_durable (H : Trace) {v t c z y}
    (first : (H.atTime v).Consecutive c z) (last : (H.atTime t).Consecutive c y)
    (vt : v≤t) (endTime : t≤H.n) (zy : z<y) :
    ∃e : H.Receipt,e.donor=c ∧ e.target=z ∧ v≤e.acquire ∧ e.acquire<t := by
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
    · exact H.consecutive_seals last (by omega : t≤s+1) (by omega) (by omega) cz zy root
  obtain ⟨e,don,targ,acq⟩:=H.clean_receipt (by omega) new clean
  exact ⟨e,don,targ,by omega,by omega⟩

/-- There is no earlier durable acquisition on the same donor row between
the observed adjacency and its eventual durable capture of the neighbor. -/
theorem next_neighbor_receipt (H : Trace) {v t c z y f g}
    (first : (H.atTime v).Consecutive c z) (last : (H.atTime t).Consecutive c y)
    (vt : v≤t) (endTime : t≤H.n) (zy : z<y) (fv : H.Tag v z f) (gt : H.Tag t y g) :
    ∃e : H.Receipt,e.donor=c ∧ e.target=z ∧ v≤e.acquire ∧ e.acquire<t ∧
      f≤e.date ∧ e.date<g ∧
      ∀r : H.Receipt, r.donor=c → v≤r.acquire → r.acquire<e.acquire → False := by
  obtain ⟨e,ed,ez,ve,et⟩:=H.neighbor_durable first last vt endTime zy
  have oa:=H.ordered t endTime
  obtain ⟨cr,yr,cy,_⟩:=last.interior oa
  obtain ⟨_,_,cz,_⟩:=first.interior (H.ordered v (by omega))
  have early:=H.live_before_death endTime (root_mem cr)
  have tag : H.Tag e.acquire z e.date:=ez ▸ e.tagOnCapture
  have source : H.Capture e.acquire c z:=by simpa only [ed,ez] using e.pair
  have bounded:=e.valid
  have before:=e.before
  have dv:=fv.1
  have df:=tag.1
  have inc : f≤e.date:=Nat.le_of_not_gt (fun lt=>tag.2.2 f lt (by omega) fv.2.1)
  have atRoot : (H.atTime (e.date+1)).Global z:=ez ▸ e.global_on_date
  obtain ⟨h,lo,hi,far⟩:=H.global_witness (by omega : e.date+1≤t) endTime atRoot (by omega) zy yr
  have hg : h≤g:=Nat.le_of_not_gt (fun lt=>gt.2.2 h lt hi (.inr far))
  refine ⟨e,ed,ez,ve,et,inc,by omega,?_⟩
  intro r rd vr re
  have old : H.Capture r.acquire c r.target:=by simpa only [rd] using r.pair
  obtain ⟨_,rr,cw,_⟩:=(H.capture_path old).interior (H.ordered _ (by omega))
  obtain ⟨_,zr,_,_⟩:=(H.capture_path source).interior (H.ordered _ (by omega))
  rcases Nat.lt_trichotomy r.target z with smaller|same|larger
  · exact H.consecutive_seals first vr (by omega) (by omega) cw smaller rr
  · rw [same] at old
    obtain ⟨u,ru,ue,hit⟩:=H.far_before_recapture (by omega) (by omega) old source re (by omega)
    have date:=r.tagOnCapture.1
    exact r.tagOnRelease.2.2 u (by omega) (by omega) (.inr (same ▸ hit))
  · exact H.capture_seals old (by omega : r.acquire≤e.acquire) (by omega) (by omega) cz larger zr

end Trace
end DequeSplay
