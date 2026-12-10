import Splay.CleanCapture

/-! Assign a discarded capture to its first individual far event. No two
actual captures can charge the same event, including on the same pop. -/
namespace DequeSplay
open Forest
namespace Forest

theorem ordered_has_one_loser {s : Forest} (o : s.Ordered) {p q z : Nat}
    (a : (p,z)∈s.links) (b : (q,z)∈s.links) : p=q := by
  induction s using pairOff.induct with
  | case1 | case2 => simp [links] at a
  | case3 x X y Y rs ih =>
    have o' := (List.pairwise_cons.mp o).2
    have sub := (List.pairwise_append.mp o').2.1
    have ylt := (List.pairwise_cons.mp sub).1
    have or := (List.pairwise_append.mp (List.pairwise_cons.mp sub).2).2.1
    simp only [links,List.mem_cons,Prod.mk.injEq] at a b
    rcases a with ⟨rfl,rfl⟩|a <;> rcases b with ⟨rfl,eq⟩|b
    · rfl
    · have h := (rs.links_inputs _ _ b).2
      exact (Nat.lt_irrefl _ (ylt _ (List.mem_append_right _ (root_mem h)))).elim
    · subst y
      have h := (rs.links_inputs _ _ a).2
      exact (Nat.lt_irrefl _ (ylt _ (List.mem_append_right _ (root_mem h)))).elim
    · exact ih or a b

end Forest
namespace Trace

def FirstFar (H : Trace) (v p z f : Nat) : Prop :=
  v<f ∧ f<p ∧ (H.op f).Far z ∧ ∀t, v<t → t<f → ¬(H.op t).Far z

theorem firstFar_exists (H : Trace) {v p z} (h : ∃f, v<f ∧ f<p ∧ (H.op f).Far z) :
    ∃f, H.FirstFar v p z f := by
  obtain ⟨f,hf⟩ := h
  induction f using Nat.strongRecOn with
  | ind f ih =>
    by_cases earlier : ∃t, v<t ∧ t<f ∧ (H.op t).Far z
    · obtain ⟨t,lo,hi,hit⟩ := earlier
      exact ih t hi ⟨lo,Nat.lt_trans hi hf.2.1,hit⟩
    · exact ⟨f,hf.1,hf.2.1,hf.2.2,fun t lo hi hit=>earlier ⟨t,lo,hi,hit⟩⟩

theorem capture_donor_unique (H : Trace) {v p q z} (valid : v<H.n)
    (a : H.Capture v p z) (b : H.Capture v q z) : p=q := by
  obtain ⟨hp,_⟩ := H.capture_installs valid a
  unfold Capture pairs at a b
  rw [hp] at a b
  cases eq : H.atTime v with
  | nil => simp [eq] at a
  | cons u U tail =>
    rw [eq] at a b
    have ord := H.ordered v (by omega)
    rw [eq] at ord
    exact ordered_has_one_loser (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1 a b

/-- If this same target returns to the path before an earlier donor dies,
at least one genuine far step on the target has already occurred. -/
theorem far_before_recapture (H : Trace) {v w p q z} (vv : v<H.n) (wv : w<H.n)
    (a : H.Capture v p z) (b : H.Capture w q z) (ord : v<w) (overlap : w≤p) :
    ∃f, v<f ∧ f<w ∧ (H.op f).Far z := by
  apply Classical.byContradiction; intro none
  have edge := (H.capture_installs vv a).2
  have edgeW := interval_induction (P:=fun t=>(p,z)∈(H.atTime t).edges)
    (by omega : v+1≤w) edge (fun t lo hi m=>
      (H.step t (by omega)).keep_edge m (by omega) (fun h=>none ⟨t,by omega,hi,h⟩))
  obtain ⟨K,own,child⟩ := edge_owner edgeW
  have roots := (H.capture_path b).interior (H.ordered w (by omega))
  exact root_not_below (H.ordered w (by omega)) own (root_mem child) roots.2.1

theorem firstFar_unique (H : Trace) {v w p q z y f} (vv : v<H.n) (wv : w<H.n)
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
      (show w≤a by have := fb.1; have := fa.2.1; omega)
    exact fa.2.2.2 g low (by have := fb.1; omega) gfar
  have nw := rule vv wv captureA captureB firstA firstB
  have nv := rule wv vv captureB captureA firstB firstA
  have sameRow : v=w := by omega
  subst w
  exact ⟨rfl,H.capture_donor_unique vv captureA captureB,rfl⟩

end Trace
end DequeSplay

