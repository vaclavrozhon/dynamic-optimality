import Splay.CaptureCharge

/-! The leftmost ordinary descendant of a forest vertex is the first sibling
on the same near spine. We need only the threshold predicate, so an explicit
choice of the first sibling or of a representative tree is unnecessary. -/
namespace DequeSplay.Forest

def Top (s : Forest) (x u : Nat) : Prop :=
  x∈s.roots ∧ ∃y, y∈s.roots ∧ y≤u

def Private (s : Forest) (x u : Nat) : Prop :=
  ∃p K, s.Has p K ∧ K.Top x u

def Reaches (s : Forest) (x u : Nat) : Prop := s.Top x u ∨ s.Private x u

theorem Top.mono {s : Forest} {x u v} (h : s.Top x u) (uv : u≤v) : s.Top x v := by
  obtain ⟨hx,y,r,le⟩ := h
  exact ⟨hx,y,r,Nat.le_trans le uv⟩

theorem Reaches.mono {s : Forest} {x u v} (h : s.Reaches x u) (uv : u≤v) : s.Reaches x v := by
  rcases h with top|⟨p,K,own,child⟩
  · exact .inl (top.mono uv)
  · exact .inr ⟨p,K,own,child.mono uv⟩

theorem Top.self {s : Forest} {x u} (root : x∈s.roots) (le : x≤u) : s.Top x u :=
  ⟨root,x,root,le⟩

theorem Reaches.key {s : Forest} {x u} (h : s.Reaches x u) : x∈s.labels := by
  rcases h with top|⟨p,K,own,child⟩
  · exact root_mem top.1
  · exact has_descendant own (root_mem child.1)

theorem self_reaches {s : Forest} {x u} (m : x∈s.labels) (le : x≤u) : s.Reaches x u := by
  by_cases yes : x∈s.roots
  · exact .inl (Top.self yes le)
  · obtain ⟨p,K,own,child,_⟩ := parent_of_hidden s m yes
    exact .inr ⟨p,K,own,Top.self child le⟩

theorem owner_after_visible {s K : Forest} {p x owner : Nat} (o : s.Ordered)
    (root : p∈s.roots) (px : p<x) (own : s.Has owner K) (child : x∈K.labels) : p≤owner := by
  induction s with
  | nil => simp [roots] at root
  | cons a A rest ih jh =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp o
    obtain ⟨_,ord,apart⟩ := List.pairwise_append.mp tail
    rcases List.mem_cons.mp root with rfl|r
    · have key := has_key own
      simp only [labels,List.mem_cons,List.mem_append] at key
      rcases key with eq|m|m
      · omega
      · exact Nat.le_of_lt (lo _ (List.mem_append_left _ m))
      · exact Nat.le_of_lt (lo _ (List.mem_append_right _ m))
    · rcases has_cons.mp own with ⟨rfl,rfl⟩|inside|inside
      · have := apart _ child _ (root_mem r); omega
      · have := apart _ (has_descendant inside child) _ (root_mem r); omega
      · exact jh ord r inside

theorem outer_visible {s : Forest} {p x : Nat} (o : s.Ordered) (pLive : p∈s.roots)
    (px : p<x) (h : s.Reaches x p) : x∈s.roots := by
  rcases h with top|⟨owner,K,own,child⟩
  · exact top.1
  · obtain ⟨xr,y,yr,below⟩ := child
    have lo := owner_after_visible o pLive px own (root_mem xr)
    have hi := owner_lt o own (root_mem yr)
    omega

theorem unique_parent {s K L : Forest} {a b x : Nat} (o : s.Ordered)
    (ha : s.Has a K) (hb : s.Has b L) (ka : x∈K.roots) (lb : x∈L.roots) : a=b := by
  induction s with
  | nil => simp at ha
  | cons p C rest ih jh =>
    obtain ⟨_,tail⟩ := List.pairwise_cons.mp o
    obtain ⟨oc,orr,sep⟩ := List.pairwise_append.mp tail
    rcases has_cons.mp ha with ⟨rfl,rfl⟩|a|a <;> rcases has_cons.mp hb with ⟨rfl,rfl⟩|b|b
    · rfl
    · exact (root_not_below oc b (root_mem lb) ka).elim
    · have := sep x (root_mem ka) x (has_descendant b (root_mem lb)); omega
    · exact (root_not_below oc a (root_mem ka) lb).elim
    · exact ih oc a b
    · have := sep x (has_descendant a (root_mem ka)) x (has_descendant b (root_mem lb)); omega
    · have := sep x (root_mem lb) x (has_descendant a (root_mem ka)); omega
    · have := sep x (has_descendant b (root_mem lb)) x (has_descendant a (root_mem ka)); omega
    · exact jh orr a b

theorem edge_blocks {s : Forest} {p x : Nat} (o : s.Ordered) (edge : (p,x)∈s.edges) :
    ¬s.Reaches x p := by
  obtain ⟨K,own,child⟩ := edge_owner edge
  rintro (top|⟨q,L,other,xr,y,yr,yp⟩)
  · exact root_not_below o own (root_mem child) top.1
  · obtain rfl := unique_parent o own other child xr
    have := owner_lt o other (root_mem yr); omega

end DequeSplay.Forest

