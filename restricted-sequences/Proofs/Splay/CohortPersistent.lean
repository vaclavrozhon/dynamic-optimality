import Splay.CleanCapture

/-! A true pair covered by a farther old root is persistent. The exact
child-list prefix installed by the pair stays intact until its donor dies. -/
namespace DequeSplay
open Forest

namespace Forest

theorem actual_install {s : Forest} {x y : Nat} (link : (x,y)∈s.links) :
    ∃X Y, s.Has x X ∧ s.Has y Y ∧ s.pairOff.Has x (X++one y Y) := by
  induction s using pairOff.induct with
  | case1 => simp [links] at link
  | case2 => simp [links] at link
  | case3 a A b B tail ih =>
    simp only [links,List.mem_cons,Prod.mk.injEq] at link
    rcases link with ⟨rfl,rfl⟩|old
    · exact ⟨A,B,by simp,by simp,by simp [pairOff]⟩
    · obtain ⟨X,Y,hx,hy,installed⟩ := ih old
      exact ⟨X,Y,by simp [hx],by simp [hy],by simp [pairOff,installed]⟩

end Forest

namespace Trace

theorem guarded_persistent (H : Trace) {t p z β : Nat} (valid : t<H.n)
    (pair : H.Capture t p z) (high : z<β) (farther : β∈(H.atTime t).roots) :
    ∀i,t<i → i<p → ¬(H.op i).Far z := by
  obtain ⟨isPop,edge⟩ := H.capture_installs valid pair
  have s := H.step t valid
  rw [isPop] at s
  obtain ⟨_,kids,rest,start,finished⟩ := s.next_pop
  change (p,z)∈H.pairs t at pair
  simp only [pairs,isPop,start] at pair
  obtain ⟨K,Z,own,child,attach⟩ := actual_install pair
  have ownBefore : (H.atTime t).Has p K := by rw [start]; simp [own]
  have childBefore : (H.atTime t).Has z Z := by rw [start]; simp [child]
  have ord := H.ordered t (by omega)
  have notK : β∉K.labels := fun m => root_not_below ord ownBefore m farther
  have notZ : β∉Z.labels := fun m => root_not_below ord childBefore m farther
  let full := K++one z Z
  have outside : β∉full.labels := by simp [full,one,labels,Nat.ne_of_gt high,notK,notZ]
  have old : (H.atTime (t+1)).Prefix p full := by
    refine ⟨nil,?_⟩
    rw [finished,append_nil]
    exact has_append.mpr (.inr attach)
  have after := (H.atTime (t+1)).edge_labels edge
  have late := H.live_before_death (by omega) after.1
  obtain ⟨endP,_⟩ := H.exact_death (by omega) after.1
  have pz : p<z := by
    obtain ⟨K',h,q⟩ := edge_owner edge
    exact owner_lt (H.ordered (t+1) (by omega)) h (root_mem q)
  have beta := (H.step t valid).survives (root_mem farther) (by omega : t<β)
  intro i ti ip bad
  have ft := H.protected_until (show t+1≤i+1 by omega) (by omega) (by omega)
    (by omega : p<β) old beta outside
  have root := (H.step i (by omega)).root_after (.inr bad)
  have active : z∈(H.atTime (i+1)).roots := by
    obtain ⟨w,k,split⟩ := root
    rw [split]; simp [one,roots]
  exact ft.hidden (H.ordered _ (by omega)) (by simp [full,one,labels]) active

theorem guarded_receipt (H : Trace) {t p z β : Nat} (valid : t<H.n)
    (pair : H.Capture t p z) (high : z<β) (farther : β∈(H.atTime t).roots) :
    ∃e : H.Receipt, e.donor=p ∧ e.target=z ∧ e.acquire=t :=
  H.clean_receipt valid pair (H.guarded_persistent valid pair high farther)

end Trace
end DequeSplay
