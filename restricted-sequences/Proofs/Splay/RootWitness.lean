import Splay.Trace

/-! A root occurrence of the smaller key separates all later near visits
to a larger key from its earlier generation. -/
namespace DequeSplay
namespace Forest

theorem edge_labels (s : Forest) {x y : Nat} (m : (x,y)∈s.edges) :
    x∈s.labels ∧ y∈s.labels := by
  induction s with
  | nil => simp [edges] at m
  | cons p kids rest ih jh =>
    simp only [edges,List.mem_append,List.mem_map] at m
    simp only [labels,List.mem_cons,List.mem_append]
    rcases m with (⟨z,m,eq⟩|m)|m
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨.inl rfl,.inr (.inl (root_mem m))⟩
    · have ⟨a,b⟩ := ih m; exact ⟨.inr (.inl a),.inr (.inl b)⟩
    · have ⟨a,b⟩ := jh m; exact ⟨.inr (.inr a),.inr (.inr b)⟩

/-- The ordinary BST root is the last member of the forest. -/
def Global (s : Forest) (w : Nat) := ∃ pre kids, s=pre++one w kids

/-- The key is hidden from near access and from all owners that die
before the given guard. -/
def Parked (s : Forest) (w z : Nat) := z∉s.roots ∧ ∀u, (u,z)∈s.edges → w≤u

theorem global_live {s : Forest} {w : Nat} (g : s.Global w) : w∈s.labels := by
  obtain ⟨pre,kids,rfl⟩ := g; simp [one,labels]

theorem parked_at_root {s : Forest} {w z : Nat} (g : s.Global w) (o : s.Ordered)
    (lt : w<z) : s.Parked w z := by
  obtain ⟨pre,kids,rfl⟩ := g
  unfold Ordered at o
  simp only [labels_append,one,labels,List.append_nil] at o
  obtain ⟨_,tail,across⟩ := List.pairwise_append.mp o
  have near : ∀p∈pre.labels,p<w := fun p m => across p m w List.mem_cons_self
  have far : ∀p∈kids.labels,w<p := (List.pairwise_cons.mp tail).1
  constructor
  · simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    rintro (p|eq)
    · have := near _ (root_mem p); omega
    · omega
  · intro u m
    simp only [edges_append,one,edges,List.append_nil,List.mem_append,List.mem_map,
      Prod.mk.injEq] at m
    rcases m with m|(⟨j,m,e,_⟩|m)
    · have := near _ (pre.edge_labels m).2; omega
    · omega
    · have := far _ (kids.edge_labels m).1; omega

end Forest

def Op.Far (op : Op) (y : Nat) : Prop := op=.shift y ∨ op=.pushMax y
def Op.Root (op : Op) (y : Nat) : Prop := op=.push y ∨ op.Far y

open Forest
namespace Step

theorem root_after {t a op b w} (e : Step t a op b) (hw : op.Root w) : b.Global w := by
  cases e with
  | push x s =>
    have h : x=w := by simpa [Op.Root,Op.Far] using hw
    subst x; exact ⟨.nil,_,rfl⟩
  | pushMax x s =>
    have h : x=w := by simpa [Op.Root,Op.Far] using hw
    subst x; exact ⟨_,.nil,rfl⟩
  | shift pre kids Y p y =>
    have h : y=w := by simpa [Op.Root,Op.Far] using hw
    subst y; exact ⟨_,Y,rfl⟩
  | pop => simp [Op.Root,Op.Far] at hw

theorem survives {t a op b w} (e : Step t a op b) (mw : w∈a.labels) (early : t<w) :
    w∈b.labels := by
  cases e with
  | push | pushMax => simp [one,labels,mw]
  | shift => simpa [one,labels,List.append_assoc] using mw
  | pop kids rest =>
    simp only [labels,List.mem_cons] at mw
    simp only [labels_append,labels_pairOff]
    rcases mw with h|h
    · omega
    · exact h

theorem parked_step {t a op b w z} (e : Step t a op b) (old : a.Parked w z)
    (mw : w∈a.labels) (early : t<w) (lt : w<z) (no : ¬op.Far z) : b.Parked w z := by
  rcases old with ⟨nr,owners⟩
  cases e with
  | push x s future small =>
    have ineq := small _ mw
    constructor
    · simp only [one,roots,List.mem_cons,List.not_mem_nil,or_false]; omega
    · intro u m
      simp only [one,edges,List.append_nil,List.mem_append,List.mem_map,Prod.mk.injEq] at m
      rcases m with ⟨_,h,_,rfl⟩|m
      · exact (nr h).elim
      · exact owners u m
  | pushMax x s =>
    have ne : x≠z := fun h=>no (.inr (congrArg Op.pushMax h))
    constructor
    · simp [one,roots,nr,Ne.symm ne]
    · simpa [one,edges,roots] using owners
  | shift pre kids Y p y =>
    have ne : y≠z := fun h=>no (.inl (congrArg Op.shift h))
    constructor
    · simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at nr ⊢
      grind
    · intro u m; apply owners u
      simp only [edges_append,one,edges,roots_append,roots,List.map_append,List.map_cons,List.map_nil,
        List.append_nil,List.mem_append,List.mem_cons,Prod.mk.injEq] at m ⊢
      grind
  | pop kids rest =>
    have noChild : z∉kids.roots := by
      intro h
      have m : (t,z)∈(cons t kids rest).edges := by
        simp only [edges,List.mem_append,List.mem_map,Prod.mk.injEq]
        exact .inl (.inl ⟨z,h,trivial,rfl⟩)
      have hle := owners t m; omega
    constructor
    · simp only [roots_append,List.mem_append]
      rintro (h|h)
      · exact noChild h
      · exact nr (List.mem_cons_of_mem _ (rest.pairOff_roots _ h))
    · intro u m
      simp only [edges_append,List.mem_append,Forest.pairOff_edges] at m
      rcases m with m|m|m
      · exact owners u (by simp [edges,m])
      · exact owners u (by simp [edges,m])
      · exact (nr (List.mem_cons_of_mem _ (rest.links_inputs _ _ m).2)).elim

end Step

namespace Trace

theorem global_witness (H : Trace) {i j w z : Nat} (ij : i≤j) (valid : j≤H.n)
    (atRoot : (H.atTime i).Global w) (guard : j≤w) (lt : w<z)
    (visit : z∈(H.atTime j).roots) : ∃f, i≤f ∧ f<j ∧ (H.op f).Far z := by
  apply Classical.byContradiction; intro none
  have no : ∀t,i≤t→t<j→¬(H.op t).Far z := fun t a b c=>none ⟨t,a,b,c⟩
  have persist : ∀t,i≤t→t≤j→w∈(H.atTime t).labels ∧ (H.atTime t).Parked w z := by
    intro t
    induction t with
    | zero =>
      intro h hj; have e : i=0 := by omega
      subst i; exact ⟨global_live atRoot,parked_at_root atRoot (H.ordered 0 (by omega)) lt⟩
    | succ t ih =>
      intro h hj; by_cases eq : i=t+1
      · subst i; exact ⟨global_live atRoot,parked_at_root atRoot (H.ordered _ (by omega)) lt⟩
      · have ⟨mw,pk⟩ := ih (by omega) (by omega)
        have step := H.step t (by omega)
        exact ⟨step.survives mw (by omega),step.parked_step pk mw (by omega) lt (no _ (by omega) (by omega))⟩
  exact (persist j ij (by omega)).2.1 visit

end Trace
end DequeSplay
