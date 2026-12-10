import Splay.Snapshot

namespace DequeSplay.Forest

theorem roots_sublist (s : Forest) : s.roots.Sublist s.labels := by
  induction s with
  | nil => exact List.Sublist.refl _
  | cons x C r _ ih =>
    apply List.Sublist.cons_cons
    exact ih.trans (List.sublist_append_right ..)

theorem roots_ordered {s : Forest} (o : s.Ordered) : s.roots.Pairwise (·<·) :=
  o.sublist s.roots_sublist

theorem links_ordered {s : Forest} (o : s.Ordered) :
    s.links.Pairwise (fun a b=>a.2<b.1) := by
  induction s using pairOff.induct with
  | case1 | case2 => simp [links]
  | case3 a A b B r ih =>
    have oa := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have ob := List.pairwise_cons.mp oa
    have ors := (List.pairwise_append.mp ob.2).2.1
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih ors⟩; rintro ⟨x,y⟩ h
    exact ob.1 _ (List.mem_append_right _ (root_mem (r.links_inputs _ _ h).1))

def Interval (P : Nat→Prop) (xs : List Nat) : Prop :=
  ∀x∈xs, ∀y∈xs, ∀z∈xs, x<y → y<z → P x → P z → P y

def Initial (P : Nat→Prop) (xs : List Nat) : Prop :=
  ∀x∈xs, ∀y∈xs, x<y → P y → P x

private theorem initial_count {s : Forest} (o : s.Ordered) (P : Nat→Bool)
    (initial : Initial (fun x=>P x=true) s.roots) :
    (s.roots.filter P).length≤2*(s.links.filter (fun p=>P p.1 && P p.2)).length+1 := by
  induction s using pairOff.induct with
  | case1 => simp [roots,links]
  | case2 x => cases h : P x <;> simp [roots,links,h]
  | case3 a A b B r ih =>
    have ord := roots_ordered o
    have p := List.pairwise_cons.mp ord
    have after := List.pairwise_cons.mp p.2
    have tail := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have ors := (List.pairwise_append.mp (List.pairwise_cons.mp tail).2).2.1
    have sub : r.roots⊆(cons a A (cons b B r)).roots := fun _ h=>by simp [roots,h]
    have sliced := ih ors (fun x hx y hy=>initial x (sub hx) y (sub hy))
    by_cases aa : P a=true <;> by_cases bb : P b=true
    · simp [roots,links,aa,bb] at *; omega
    · have empty : r.roots.filter P=[] := List.filter_eq_nil_iff.mpr (by
        intro x m
        have bx := after.1 _ m
        have impossible : P x≠true := fun t=>bb (initial b (by simp [roots]) x (sub m) bx t)
        simpa using impossible)
      simp [roots,links,aa,bb,empty]
    · exact (aa (initial a (by simp [roots]) b (by simp [roots]) (p.1 _ (by simp [roots])) bb)).elim
    · simp [roots,links,aa,bb]; omega

theorem interval_count {s : Forest} (o : s.Ordered) (P : Nat→Bool)
    (intv : Interval (fun x=>P x=true) s.roots) :
    (s.roots.filter P).length≤2*(s.links.filter (fun p=>P p.1 && P p.2)).length+2 := by
  induction s using pairOff.induct with
  | case1 => simp [roots,links]
  | case2 x => cases h : P x <;> simp [roots,links,h]
  | case3 a A b B r ih =>
    have ord := roots_ordered o
    have p := List.pairwise_cons.mp ord
    have after := List.pairwise_cons.mp p.2
    have tail := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have ors := (List.pairwise_append.mp (List.pairwise_cons.mp tail).2).2.1
    have sub : r.roots⊆(cons a A (cons b B r)).roots := fun _ h=>by simp [roots,h]
    have sliced := ih ors (fun x hx y hy z hz=>intv x (sub hx) y (sub hy) z (sub hz))
    by_cases aa : P a=true <;> by_cases bb : P b=true
    · simp [roots,links,aa,bb] at *; omega
    · have empty : r.roots.filter P=[] := List.filter_eq_nil_iff.mpr (by
        intro x m
        have bx := after.1 _ m
        have impossible : P x≠true := fun t=>bb (intv a (by simp [roots]) b (by simp [roots])
          x (sub m) (p.1 _ (by simp [roots])) bx aa t)
        simpa using impossible)
      simp [roots,links,aa,bb,empty]
    · have prefixOk : Initial (fun x=>P x=true) r.roots := fun x xm y ym lt py=>
        intv b (by simp [roots]) x (sub xm) y (sub ym) (after.1 _ xm) lt bb py
      have bound := initial_count ors P prefixOk
      simp [roots,links,aa,bb]; omega
    · simp [roots,links,aa,bb]; omega

end DequeSplay.Forest

