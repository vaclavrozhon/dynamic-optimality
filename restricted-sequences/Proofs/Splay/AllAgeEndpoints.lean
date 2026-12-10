import Splay.AllAgeCases
import Splay.NeighborDurable

/-! An ephemeral capture is literally on the far margin of its true pop row.
This includes the equality case where the useful tag run is the final one. -/
namespace DequeSplay
open Forest
namespace Forest

theorem Consecutive.append_left {s : Forest} {c z : Nat} (h : s.Consecutive c z) (u : Forest) :
    (u++s).Consecutive c z := by
  obtain ⟨pre,C,Z,post,rfl⟩ := h
  exact ⟨u++pre,C,Z,post,by simp⟩

theorem paired_suffix {s : Forest} {c z : Nat} (pair : (c,z)∈s.links) :
    (s.roots.getLast?=some z) ∨
    ∃y, s.Consecutive z y ∧ s.pairOff.Consecutive c y := by
  induction s using pairOff.induct with
  | case1 | case2 => simp [links] at pair
  | case3 a A b B tail ih =>
    rcases List.mem_cons.mp pair with eq|deeper
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      cases tail with
      | nil => exact .inl (by simp [roots])
      | cons y Y rest =>
        right; refine ⟨y,⟨one c A,B,Y,rest,rfl⟩,?_⟩
        cases rest with
        | nil => exact ⟨.nil,_,_,_,rfl⟩
        | cons d D rem => exact ⟨.nil,_,_,_,rfl⟩
    · rcases ih deeper with last|⟨y,old,newPath⟩
      · left
        have n : tail.roots≠[] := by
          intro empty
          simp [empty] at last
        cases eq : tail.roots with
        | nil => contradiction
        | cons a' xs => simpa [roots,eq] using last
      · right; refine ⟨y,?_,?_⟩
        · exact old.append_left (cons a A (one b B))
        · exact newPath.append_left (one a (A++one b B))

end Forest
namespace Trace

theorem capture_receipt_or_margin (H : Trace) {t c z} (valid : t<H.n) (pair : H.Capture t c z) :
    (∃e : H.Receipt, e.donor=c ∧ e.target=z ∧ e.acquire=t) ∨
    (H.atTime t).roots.getLast?=some z := by
  have pop := (H.capture_installs valid pair).1
  have step := H.step t valid
  rw [pop] at step
  obtain ⟨_,kids,rest,head,after⟩ := step.next_pop
  have inTail : (c,z)∈rest.links := by simpa [Capture,pairs,pop,head] using pair
  rcases paired_suffix inTail with last|⟨y,old,newPath⟩
  · right
    have n : rest.roots≠[] := by intro empty; simp [empty] at last
    cases eq : rest.roots with
    | nil => contradiction
    | cons a xs => simpa [head,roots,eq] using last
  · left
    have pth : (H.atTime t).Consecutive z y := head ▸ old.append_left (one t kids)
    have next : (H.atTime (t+1)).Consecutive c y := after ▸ newPath.append_left kids
    obtain ⟨e,ec,ez,lower,upper⟩ := H.neighbor_durable (H.capture_path pair) next
      (by omega) (by omega) ((pth.interior (H.ordered t (by omega))).2.2.1)
    exact ⟨e,ec,ez,by omega⟩

end Trace
end DequeSplay
