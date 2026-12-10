import Splay.CohortFollow

/-! Between two active rounds of a tracked cohort, at most one member can
be detached from the tail of a parked list. The first detached member
remains alive above every lower member. An existing private forest
cannot newly contain the first detached key before the lower key wins. -/
namespace DequeSplay.Cohort
open Forest

theorem pair_same {a : Forest} {z : Nat} {Z : Forest} (own : a.Has z Z)
    (no : ∀y,(z,y)∉a.links) : a.pairOff.Has z Z := by
  induction a using pairOff.induct with
  | case1 => simp at own
  | case2 p P => simpa [pairOff,one] using own
  | case3 x X y Y rest ih =>
    simp only [has_cons] at own
    rcases own with ⟨rfl,_⟩|m|⟨rfl,rfl⟩|m|m
    · exact (no y (by simp [links])).elim
    · simp [pairOff,m]
    · simp [pairOff]
    · simp [pairOff,m]
    · have keep := ih m (fun a ha=> no a (List.mem_cons_of_mem _ ha))
      simp [pairOff,keep]

theorem no_gain {H : Trace} {t x : Nat} {X : Forest} (valid : t<H.n)
    (alive : t<x) (own : (H.atTime t).Has x X) (no : ∀y,¬H.Capture t x y) :
    ∃Y,(H.atTime (t+1)).Has x Y ∧ ∀y∈Y.labels,y∈X.labels := by
  have st := H.step t valid
  generalize before : H.atTime t = a at st own no
  generalize after : H.atTime (t+1) = b at st ⊢
  generalize opEq : H.op t = op at st no
  cases st with
  | push w a _ _ | pushMax w a _ _ => exact ⟨X,by simp [own],fun _ m=>m⟩
  | pop K rest =>
    rcases has_cons.mp own with ⟨eq,_⟩|m|m
    · omega
    · exact ⟨X,by simp [m],fun _ h=>h⟩
    · have stay := pair_same m (fun y link=>no y (by simpa [Trace.Capture,Trace.pairs,before,opEq] using link))
      exact ⟨X,by simp [stay],fun _ h=>h⟩
  | shift pre kids Y p y =>
    by_cases eq : x=p
    · subst x
      have old := has_unique (by simpa [before] using H.ordered t (by omega)) own
        (show (pre++one p (kids++one y Y)).Has p (kids++one y Y) by simp)
      subst X
      exact ⟨kids,by simp,fun w m=>by simp [m]⟩
    · refine ⟨X,?_,fun _ h=>h⟩
      simp only [has_append,has_one] at own ⊢
      grind

theorem no_gain_between {H : Trace} {i j x : Nat} {X : Forest}
    (ij : i≤j) (valid : j≤H.n) (survives : j≤x) (own : (H.atTime i).Has x X)
    (no : ∀t,i≤t→t<j→∀y,¬H.Capture t x y) :
    ∃Y,(H.atTime j).Has x Y ∧ ∀y∈Y.labels,y∈X.labels :=
  interval_induction (P:=fun t=>∃Y,(H.atTime t).Has x Y ∧ ∀y∈Y.labels,y∈X.labels) ij
    ⟨X,own,fun _ h=>h⟩ (by
      intro t lo hi h
      obtain ⟨A,prior,sub⟩ := h
      obtain ⟨B,next,less⟩ := no_gain (by omega) (by omega) prior (no t lo hi)
      exact ⟨B,next,fun y m=>sub y (less y m)⟩)

private theorem larger_inside_global {a : Forest} {x y : Nat} (g : a.Global x) (ord : a.Ordered)
    (xy : x<y) (live : y∈a.labels) : ∃X,a.Has x X ∧ y∈X.labels := by
  obtain ⟨pre,K,rfl⟩ := g
  have low := (List.pairwise_append.mp (show (pre.labels++(one x K).labels).Pairwise (·<·) by simpa [Ordered] using ord)).2.2
  simp only [labels_append,one,labels,List.append_nil,List.mem_append,List.mem_cons] at live
  refine ⟨K,by simp,?_⟩
  rcases live with m|eq|m
  · have bad := low y m x (by simp [one,labels]); omega
  · omega
  · exact m

def Active (H : Trace) (t : Nat) (xs : List Nat) :=
  H.op t=.pop t ∧ ∃x∈xs,x∈(H.atTime t).roots

theorem Motion.shifted_member {t op a xs ys} (m : Motion t op a xs ys)
    {y} (cut : op=.shift y) (here : y∈xs) : xs=ys++[y] := by
  cases m with
  | quiet xs nf _ => exact (nf y here (.inl cut)).elim
  | steal ys w op => rw [op] at cut; rw [Op.shift.inj cut]
  | round _ _ _ row _ => rw [row] at cut; contradiction

theorem two_promotions_need_round {H s seed} (F : Follow H s seed) {i j y z : Nat}
    (start : s≤i) (order : i<j) (endT : j<H.n)
    (one : H.op i=.shift y) (two : H.op j=.shift z)
    (yi : y∈F.members i) (zj : z∈F.members j) :
    ∃u,i<u ∧ u<j ∧ Active H u (F.members u) := by
  classical
  apply Classical.byContradiction
  intro never
  have atI := F.next i start (by omega)
  have surviving := (F.shrinks (show s≤i+1 by omega) (show i+1≤j by omega) (by omega)).subset zj
  have split := atI.shifted_member one yi
  have sorted := (F.placed i start (by omega)).sorted (H.ordered i (by omega))
  rw [split] at sorted
  have zy := (List.pairwise_append.mp sorted).2.2 z surviving y (by simp)
  have gy := (H.step i (by omega)).root_after (.inr (.inl one))
  have gz := (H.step j endT).root_after (.inr (.inl two))
  have validZi := (F.placed (i+1) (by omega) (by omega)).alive surviving
  obtain ⟨K,old⟩ := has_of_key validZi
  have outer : y∉K.labels := by
    intro m
    have not := root_not_below (H.ordered (i+1) (by omega)) old m
    obtain ⟨A,B,eq⟩ := gy
    exact not (by rw [eq]; simp [Forest.one,roots])
  have late := H.live_before_death (by omega : j+1≤H.n) (global_live gz)
  have yLive := H.survives_until (by omega : i+1≤j+1) (by omega) (global_live gy) (by omega)
  obtain ⟨K',next,inside⟩ := larger_inside_global gz (H.ordered _ (by omega)) zy yLive
  have no : ∀t,i+1≤t→t<j+1→∀w,¬H.Capture t z w := by
    intro u iu uj w capture
    have fired := (H.capture_installs (by omega) capture).1
    have neq : u≠j := by rintro rfl; rw [two] at fired; contradiction
    have held := (F.shrinks (show s≤u by omega) (show u≤j by omega) (by omega)).subset zj
    have root := ((H.capture_path capture).interior (H.ordered u (by omega))).1
    exact never ⟨u,by omega,by omega,fired,z,held,root⟩
  obtain ⟨X,now,sub⟩ := no_gain_between (by omega : i+1≤j+1) (by omega) late old no
  have same := has_unique (H.ordered _ (by omega)) now next
  exact outer (sub y (same ▸ inside))

end DequeSplay.Cohort
