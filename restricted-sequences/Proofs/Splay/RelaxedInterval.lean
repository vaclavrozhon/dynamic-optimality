import Splay.RelaxedMatchGeometry
import Splay.PaidInterval

namespace DequeSplay.Relaxed.SpineMatch
open Forest

theorem physical_rowsize (m : SpineMatch) :
    m.before.roots.length=2*m.links.length+m.singles := by
  induction m <;> simp_all [before,links,singles,roots] <;> omega

theorem charges_ordered {m : SpineMatch} (o : m.before.Ordered) :
    m.links.Pairwise (fun a b=>a.2<b.1) := by
  induction m with
  | done => simp [links]
  | single a A m ih => exact ih (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
  | pair a A b B m ih =>
    have oa := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have ob := List.pairwise_cons.mp oa
    have ord := (List.pairwise_append.mp ob.2).2.1
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih ord⟩; rintro ⟨x,y⟩ h
    exact ob.1 _ (List.mem_append_right _ (root_mem (m.links_inputs _ _ h).1))

private theorem initial_count {m : SpineMatch} (o : m.before.Ordered) (P : Nat→Bool)
    (initial : Initial (fun x=>P x=true) m.before.roots) :
    (m.before.roots.filter P).length≤2*(m.links.filter (fun p=>P p.1 && P p.2)).length+m.singles+1 := by
  induction m with
  | done => simp [before,roots,links,singles]
  | single a A m ih =>
    have ord := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have sub : m.before.roots⊆(SpineMatch.single a A m).before.roots := fun _ h=>by simp [before,roots,h]
    have bound := ih ord (fun x hx y hy=>initial x (sub hx) y (sub hy))
    cases ha : P a <;> simp [before,roots,links,singles,ha] <;> omega
  | pair a A b B m ih =>
    have ord := roots_ordered o
    have p := List.pairwise_cons.mp ord
    have after := List.pairwise_cons.mp p.2
    have tail := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have ors := (List.pairwise_append.mp (List.pairwise_cons.mp tail).2).2.1
    have sub : m.before.roots⊆(SpineMatch.pair a A b B m).before.roots := fun _ h=>by simp [before,roots,h]
    have sliced := ih ors (fun x hx y hy=>initial x (sub hx) y (sub hy))
    by_cases aa : P a=true <;> by_cases bb : P b=true
    · simp [before,roots,links,singles,aa,bb] at *; omega
    · have empty : m.before.roots.filter P=[] := List.filter_eq_nil_iff.mpr (by
        intro x mem
        have bx := after.1 _ mem
        have impossible : P x≠true := fun t=>bb (initial b (by simp [before,roots]) x (sub mem) bx t)
        simpa using impossible)
      simp [before,roots,links,singles,aa,bb,empty]
    · exact (aa (initial a (by simp [before,roots]) b (by simp [before,roots]) (p.1 _ (by simp [roots])) bb)).elim
    · simp [before,roots,links,singles,aa,bb]; omega

theorem interval_count {m : SpineMatch} (o : m.before.Ordered) (P : Nat→Bool)
    (intv : Interval (fun x=>P x=true) m.before.roots) :
    (m.before.roots.filter P).length≤2*(m.links.filter (fun p=>P p.1 && P p.2)).length+m.singles+2 := by
  induction m with
  | done => simp [before,roots,links,singles]
  | single a A m ih =>
    have ord := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have sub : m.before.roots⊆(SpineMatch.single a A m).before.roots := fun _ h=>by simp [before,roots,h]
    have bound := ih ord (fun x hx y hy z hz=>intv x (sub hx) y (sub hy) z (sub hz))
    cases ha : P a <;> simp [before,roots,links,singles,ha] <;> omega
  | pair a A b B m ih =>
    have ord := roots_ordered o
    have p := List.pairwise_cons.mp ord
    have after := List.pairwise_cons.mp p.2
    have tail := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have ors := (List.pairwise_append.mp (List.pairwise_cons.mp tail).2).2.1
    have sub : m.before.roots⊆(SpineMatch.pair a A b B m).before.roots := fun _ h=>by simp [before,roots,h]
    have sliced := ih ors (fun x hx y hy z hz=>intv x (sub hx) y (sub hy) z (sub hz))
    by_cases aa : P a=true <;> by_cases bb : P b=true
    · simp [before,roots,links,singles,aa,bb] at *; omega
    · have empty : m.before.roots.filter P=[] := List.filter_eq_nil_iff.mpr (by
        intro x mem
        have bx := after.1 _ mem
        have impossible : P x≠true := fun t=>bb (intv a (by simp [before,roots]) b (by simp [before,roots])
          x (sub mem) (p.1 _ (by simp [roots])) bx aa t)
        simpa using impossible)
      simp [before,roots,links,singles,aa,bb,empty]
    · have prefixOk : Initial (fun x=>P x=true) m.before.roots := fun x xm y ym lt py=>
        intv b (by simp [before,roots]) x (sub xm) y (sub ym) (after.1 _ xm) lt bb py
      have bound := initial_count ors P prefixOk
      simp [before,roots,links,singles,aa,bb];omega
    · simp [before,roots,links,singles,aa,bb];omega

end DequeSplay.Relaxed.SpineMatch
