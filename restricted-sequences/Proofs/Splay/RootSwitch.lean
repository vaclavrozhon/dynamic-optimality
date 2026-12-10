import Splay.Ownership

/-! Three permanently co-live keys force an intermediate individual
promotion. At the crossing row the large guard need only be visible. -/
namespace DequeSplay
namespace Forest

theorem parent_of_hidden (s : Forest) {x : Nat} (m : x∈s.labels) (nr : x∉s.roots) :
    ∃ p K, s.Has p K ∧ x∈K.roots ∧ (p,x)∈s.edges := by
  induction s with
  | nil => simp [labels] at m
  | cons a A tail ih jh =>
    simp only [labels,List.mem_cons,List.mem_append] at m
    rcases m with eq|m|m
    · exact (nr (List.mem_cons.mpr (.inl eq))).elim
    · by_cases h : x∈A.roots
      · exact ⟨a,A,by simp,h,by simp [edges,h]⟩
      · obtain ⟨p,K,pk,r,ed⟩ := ih m h
        exact ⟨p,K,by simp [pk],r,by simp [edges,ed]⟩
    · obtain ⟨p,K,pk,r,ed⟩ := jh m (fun h=>nr (List.mem_cons_of_mem _ h))
      exact ⟨p,K,by simp [pk],r,by simp [edges,ed]⟩

theorem owner_lt {s K : Forest} {p z : Nat} (o : s.Ordered) (h : s.Has p K) (m : z∈K.labels) :
    p<z := by
  induction s with
  | nil => simp at h
  | cons a A rest ih jh =>
    obtain ⟨low,sub⟩ := List.pairwise_cons.mp o
    obtain ⟨oa,orr,_⟩ := List.pairwise_append.mp sub
    rcases has_cons.mp h with ⟨rfl,rfl⟩|h|h
    · exact low _ (List.mem_append_left _ m)
    · exact ih oa h
    · exact jh orr h

end Forest

theorem interval_induction {i j : Nat} {P : Nat→Prop} (ij : i≤j) (h : P i)
    (step : ∀t, i≤t → t<j → P t → P (t+1)) : P j := by
  have all : ∀t, i≤t→t≤j→P t := by
    intro t
    induction t with
    | zero =>
      intro lo _
      have eq : i=0 := by omega
      simpa [eq] using h
    | succ t ih =>
      intro lo hi
      by_cases e : i=t+1
      · simpa [e] using h
      · exact step t (by omega) (by omega) (ih (by omega) (by omega))
  exact all j ij (by omega)

open Forest
namespace Trace

theorem survives_until (H : Trace) {i j x : Nat} (ij : i≤j) (endClock : j≤H.n)
    (alive : x∈(H.atTime i).labels) (early : j≤x) : x∈(H.atTime j).labels :=
  interval_induction (P:=fun t=>x∈(H.atTime t).labels) ij alive
    (fun t _ h m=> (H.step t (by omega)).survives m (by omega))

theorem parked_until (H : Trace) {i j w x : Nat} (ij : i≤j) (endClock : j≤H.n)
    (atRoot : (H.atTime i).Global w) (early : j≤w) (lt : w<x)
    (no : ∀t,i≤t→t<j→¬(H.op t).Far x) : (H.atTime j).Parked w x := by
  have start := parked_at_root atRoot (H.ordered i (by omega)) lt
  apply interval_induction ij start
  intro t lo hi old
  have live := H.survives_until lo (by omega) (global_live atRoot) (by omega)
  exact (H.step t (by omega)).parked_step old live (by omega) lt (no t lo hi)

theorem protected_until (H : Trace) {i j p β : Nat} {K : Forest}
    (ij : i≤j) (endClock : j≤H.n) (early : j≤p) (guard : p<β)
    (old : (H.atTime i).Prefix p K) (live : β∈(H.atTime i).labels) (outside : β∉K.labels) :
    (H.atTime j).Prefix p K := by
  apply interval_induction ij old
  intro t lo hi ft
  have mt := H.survives_until lo (by omega) live (by omega)
  exact (H.step t (by omega)).prefix_protected ft (H.ordered _ (by omega)) (by omega) guard mt outside

/-- Starting immediately after the small key's root occurrence, a visit of b
followed by a visit of x before a departs forces an individual far event of x
strictly before the first visit. Both visits are pre-operation states. -/
theorem root_switch (H : Trace) {u v t a x b : Nat}
    (uv : u≤v) (vt : v≤t) (valid : t≤H.n) (early : t≤a)
    (ax : a<x) (xb : x<b) (small : (H.atTime u).Global a)
    (xLive : x∈(H.atTime u).labels)
    (large : b∈(H.atTime v).roots) (returnX : x∈(H.atTime t).roots) :
    ∃f, u≤f ∧ f<v ∧ (H.op f).Far x := by
  apply Classical.byContradiction
  intro none
  have pk := H.parked_until uv (by omega) small (by omega) ax
    (fun t lo hi h=>none ⟨t,lo,hi,h⟩)
  have xv := H.survives_until uv (by omega) xLive (by omega)
  obtain ⟨p,K,hp,hx,ed⟩ := (H.atTime v).parent_of_hidden xv pk.1
  have px := owner_lt (H.ordered v (by omega)) hp (root_mem hx)
  have ap := pk.2 p ed
  have bExt : b∉K.labels :=
    fun m => root_not_below (H.ordered v (by omega)) hp m large
  have start : (H.atTime v).Prefix p K := ⟨.nil,by simpa using hp⟩
  have keep := H.protected_until vt valid (by omega) (show p<b by omega) start (root_mem large) bExt
  exact keep.hidden (H.ordered t valid) (root_mem hx) returnX

end Trace
end DequeSplay
