import Splay.RelaxedMatchGeometry
import Splay.ExtentStep

/-! The physical subtree's left endpoint decreases only at its own far
event. The only new cases are singleton and adjacent-pair blocks on a
masked pop. All physical min/max admissions and root shifts reuse the
ordinary one-arm proof. -/
namespace DequeSplay.Relaxed
open Forest

namespace SpineMatch
theorem private_before {m : SpineMatch} {x u} (o : m.before.Ordered) (h : m.after.Private x u) :
    m.before.Private x u ∨ m.before.Top x u := by
  induction m with
  | done => simp [after] at h
  | single a A m ih =>
    have tail := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    simp only [after,private_cons] at h
    rcases h with top|inner|off
    · exact .inl (by simp [before,top])
    · exact .inl (by simp [before,inner])
    · rcases ih tail off with pri|top
      · exact .inl (by simp [before,pri])
      · exact .inr (top.extend (fun _ mem=>by simp [before,roots,mem]))
  | pair a A b B m ih =>
    have ordA := List.pairwise_cons.mp o
    have tail := List.pairwise_append.mp ordA.2
    have ordB := List.pairwise_cons.mp tail.2.1
    have ordR := (List.pairwise_append.mp ordB.2).2.1
    simp only [after,private_cons,private_append,private_one] at h
    rcases h with ab|(ha|hb)|hr
    · by_cases eq : x=b
      · subst x
        obtain ⟨_,w,wr,wu⟩ := ab
        have lo : a<w := by
          simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at wr
          rcases wr with old|rfl
          · exact ordA.1 _ (List.mem_append_left _ (root_mem old))
          · exact ordA.1 _ (List.mem_append_right _ (List.mem_cons_self ..))
        exact .inr ⟨by simp [before,roots],a,by simp [before,roots],by omega⟩
      · have back := ab.before_last eq (fun z mz=>tail.2.2 z (root_mem mz) b (by simp [labels]))
        exact .inl (by simp [before,back])
    · exact .inl (by simp [before,ha])
    · rcases hb with top|inside
      · exact .inl (by simp [before,top])
      · exact .inl (by simp [before,inside])
    · rcases ih ordR hr with pr|top
      · exact .inl (by simp [before,pr])
      · exact .inr (top.extend (fun _ mem=>by simp [before,roots,mem]))

theorem reaches_before_pop {p : Nat} {K : Forest} {m : SpineMatch} {x u}
    (o : (cons p K m.before).Ordered) (h : (K++m.after).Reaches x u) :
    (cons p K m.before).Reaches x u := by
  obtain ⟨lower,rest⟩ := List.pairwise_cons.mp o
  obtain ⟨_,ord,apart⟩ := List.pairwise_append.mp rest
  rcases h with ⟨xr,y,yr,yu⟩|inside
  · simp only [roots_append,List.mem_append] at xr yr
    rcases xr with xk|rs
    · apply Or.inr; apply private_cons.mpr; apply Or.inl
      rcases yr with yk|rr
      · exact ⟨xk,y,yk,yu⟩
      · have := apart _ (root_mem xk) _ (root_mem (m.roots_after _ rr))
        exact Top.self xk (by omega)
    · have w := m.roots_after _ rs
      have pre : p<y := by
        rcases yr with yl|yr
        · exact lower _ (List.mem_append_left _ (root_mem yl))
        · exact lower _ (List.mem_append_right _ (root_mem (m.roots_after _ yr)))
      exact .inl ⟨by simp [roots,w],p,by simp [roots],by omega⟩
  · rcases private_append.mp inside with fromK|fromR
    · exact .inr (by simp [fromK])
    · rcases private_before ord fromR with rPriv|rTop
      · exact .inr (by simp [rPriv])
      · exact .inl (rTop.extend (fun _ mem=>by simp [roots,mem]))

end SpineMatch

theorem Step.extent_step {q t a op es b x u} (e : Step q t a op es b) (o : a.Ordered)
    (old : x∈a.labels) (no : ¬op.Far x) (now : b.Reaches x u) : a.Reaches x u := by
  cases e with
  | push y s f lo => exact (DequeSplay.Step.push y _ f lo).extent_step o old no now
  | pushMax y s f high => exact (DequeSplay.Step.pushMax y _ f high).extent_step o old no now
  | shift pre kids Y p y => exact (DequeSplay.Step.shift (t:=t) pre kids Y p y).extent_step o old no now
  | pop => exact SpineMatch.reaches_before_pop o now

end DequeSplay.Relaxed
