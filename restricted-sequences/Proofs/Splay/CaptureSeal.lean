import Splay.Calendar

/-! Consecutive roots on an actual pop path enclose all intermediate live
keys under the smaller root. They remain unavailable for near access
early its own removal, even if the captured larger root is stolen. -/
namespace DequeSplay
open Forest

namespace Forest

def Consecutive (s : Forest) (p z : Nat) : Prop :=
  ∃pre P Z post, s=pre++cons p P (cons z Z post)

theorem links_consecutive {s : Forest} {p z} (m : (p,z)∈s.links) : s.Consecutive p z := by
  induction s using pairOff.induct with
  | case1 | case2 => simp [links] at m
  | case3 a A b B rest ih =>
    rcases List.mem_cons.mp m with eq|later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨.nil,A,B,rest,rfl⟩
    · obtain ⟨pre,P,Z,post,eq⟩ := ih later
      exact ⟨cons a A (cons b B pre),P,Z,post,by rw [eq]; rfl⟩

theorem Consecutive.interior {s : Forest} {p z} (c : s.Consecutive p z)
    (o : s.Ordered) :
    p∈s.roots ∧ z∈s.roots ∧ p<z ∧
    ∃P, s.Has p P ∧ z∉P.labels ∧
      ∀x, x∈s.labels → p<x → x<z → x∈P.labels := by
  obtain ⟨pre,P,Z,post,rfl⟩ := c
  have ord : (pre.labels++p::(P.labels++z::(Z.labels++post.labels))).Pairwise (·<·) := by
    simpa only [Ordered,labels_append,labels] using o
  obtain ⟨_,rest,lower⟩ := List.pairwise_append.mp ord
  obtain ⟨fromP,tail⟩ := List.pairwise_cons.mp rest
  obtain ⟨_,lastPart,privateLt⟩ := List.pairwise_append.mp tail
  have fromZ := (List.pairwise_cons.mp lastPart).1
  refine ⟨by simp [roots],by simp [roots],fromP z (by simp),P,by simp,?_,?_⟩
  · intro m
    exact Nat.lt_irrefl _ (privateLt z m z List.mem_cons_self)
  · intro x m px xz
    simp only [labels_append,labels,List.mem_append,List.mem_cons] at m
    rcases m with m|rfl|m|rfl|m
    · have := lower x m p List.mem_cons_self; omega
    · omega
    · exact m
    · omega
    · have := fromZ x (List.mem_append.mpr m); omega

end Forest

namespace Step

theorem between_origin {t a b op p x z} (s : Step t a op b)
    (pLive : p∈a.labels) (zLive : z∈a.labels) (px : p<x) (xz : x<z)
    (xLive : x∈b.labels) : x∈a.labels := by
  rcases s.origin xLive with m|birth
  · exact m
  · rcases birth with eq|eq
    · subst op
      have := s.min_born_lt pLive; omega
    · subst op
      cases s with
      | pushMax _ _ _ big => have := big z zLive; omega

end Step

namespace Trace

def Capture (H : Trace) (v p z : Nat) : Prop := (p,z)∈H.pairs v

theorem capture_path (H : Trace) {v p z} (pair : H.Capture v p z) :
    (H.atTime v).Consecutive p z := by
  unfold Capture pairs at pair
  cases hop : H.op v <;> rw [hop] at pair <;> try simp at pair
  cases sf : H.atTime v with
  | nil => simp [sf] at pair
  | cons a A rest =>
    simp only [sf] at pair
    obtain ⟨pre,P,Z,post,eq⟩ := links_consecutive pair
    exact ⟨cons a A pre,P,Z,post,by rw [eq]; rfl⟩

/-- A key appearing strictly between two already live endpoints was already
present at the earlier cut. Both endpoints stay live up to the later cut. -/
theorem between_cut (H : Trace) {i j p x z} (ij : i≤j) (valid : j≤H.n)
    (early : j≤p) (px : p<x) (xz : x<z) (pLive : p∈(H.atTime i).labels)
    (zLive : z∈(H.atTime i).labels) (xLive : x∈(H.atTime j).labels) :
    x∈(H.atTime i).labels := by
  have walk := interval_induction (P:=fun k=> x∈(H.atTime k).labels → x∈(H.atTime i).labels)
    ij (fun h=>h) (fun k ik kj old m=>old <| (H.step k (by omega)).between_origin
      (H.survives_until ik (by omega) pLive (by omega))
      (H.survives_until ik (by omega) zLive (by omega)) px xz m)
  exact walk xLive

theorem capture_seals (H : Trace) {v p x z t} (pair : H.Capture v p z)
    (vt : v≤t) (valid : t≤H.n) (early : t≤p) (px : p<x) (xz : x<z) :
    x∉(H.atTime t).roots := by
  obtain ⟨pr,zr,_,K,own,outside,interior⟩ :=
    (H.capture_path pair).interior (H.ordered v (by omega))
  intro xr
  have old := H.between_cut vt valid early px xz (root_mem pr) (root_mem zr) (root_mem xr)
  have kept : (H.atTime v).Prefix p K := ⟨.nil,by simpa using own⟩
  have hidden := H.protected_until vt valid early (show p<z by omega) kept (root_mem zr) outside
  exact hidden.hidden (H.ordered t valid) (interior x old px xz) xr

end Trace
end DequeSplay

