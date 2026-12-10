import Splay.CohortMatching

/-! An arbitrary contiguous run of one sibling list can be followed in the
physical ordered-forest representation. Parking suspends its clock. The
only losses away from an active pairing round are individual promotions
of the last member of its parked run. -/
namespace DequeSplay.Cohort
open Forest

inductive Place (s : Forest) (xs : List Nat) : Prop
  | active (pre post : List Nat) (eq : s.roots=pre++xs++post)
  | parked (owner : Nat) (K : Forest) (pre post : List Nat)
      (actual : s.Has owner K) (eq : K.roots=pre++xs++post)

theorem Place.alive {a xs} (p : Place a xs) {y} (hy : y∈xs) : y∈a.labels := by
  cases p with
  | active pre post eq => exact root_mem (by rw [eq]; simp [hy])
  | parked x K pre post actual eq => exact has_descendant actual (root_mem (by rw [eq]; simp [hy]))

private theorem hidden_run {a : Forest} (o : a.Ordered)
    {x : Nat} {K : Forest} {pre xs post : List Nat} (k : a.Has x K)
    (eq : K.roots=pre++xs++post) : ∀y∈xs,y∉a.roots := by
  intro y hy
  exact root_not_below o k (root_mem (by rw [eq]; simp [hy]))

/-- Local trace of the selected block. Passive states certify lack of any
own promotion and lack of any appearance on a current true pop. -/
inductive Motion (t : Nat) (op : Op) (a : Forest) : List Nat→List Nat→Prop
  | quiet (xs : List Nat) (noFar : ∀y∈xs,¬op.Far y)
      (sleep : op=.pop t → ∀y∈xs,y∉a.roots) : Motion t op a xs xs
  | steal (ys : List Nat) (y : Nat) (cut : op=.shift y) : Motion t op a (ys++[y]) ys
  | round (pre xs post : List Nat) (row : op=.pop t) (path : a.roots=pre++xs++post) :
      Motion t op a xs (keep (advance false pre) xs)

theorem Motion.subset {t op a xs ys} (m : Motion t op a xs ys) : ys.Sublist xs := by
  cases m with
  | quiet xs => exact List.Sublist.refl _
  | steal ys y cut => exact List.sublist_append_left .. 
  | round pre xs post row path => exact keep_sublist _ _

private theorem cut_list {kids pre xs post : List Nat} {y : Nat}
    (eq : kids++[y]=pre++xs++post) (non : xs≠[]) :
    (∃tail, kids=pre++xs++tail) ∨ ∃ys, xs=ys++[y] ∧ kids=pre++ys := by
  by_cases npost : post=[]
  · subst post
    have pieces := List.dropLast_concat_getLast non
    have same : kids++[y]=(pre++xs.dropLast)++[xs.getLast non] := by
      rw [List.append_assoc,pieces]
      simpa using eq
    obtain ⟨left,last⟩ := List.append_singleton_inj.mp same
    exact .inr ⟨xs.dropLast,last ▸ pieces.symm,left⟩
  · have drop := congrArg List.dropLast eq
    exact .inl ⟨post.dropLast,by simpa only [List.dropLast_concat,List.dropLast_append_of_ne_nil npost] using drop⟩

theorem move {t : Nat} {a b : Forest} {op : Op} (step : Step t a op b) (ord : a.Ordered)
    {xs : List Nat} (placed : Place a xs) :
    ∃ys, Place b ys ∧ Motion t op a xs ys := by
  by_cases empty : xs=[]
  · subst xs
    exact ⟨[],.active [] b.roots rfl,.quiet [] (by simp) (by simp)⟩
  cases step with
  | push x s future small =>
    refine ⟨xs,?_,.quiet xs (by simp [Op.Far]) (by simp)⟩
    cases placed with
    | active pre post eq => exact .parked x _ pre post (by simp) eq
    | parked p K pre post own eq => exact .parked p K pre post (by simp [own]) eq
  | pushMax x s future big =>
    have fresh : ∀y∈xs,¬(Op.pushMax x).Far y := by
      intro y hy hf
      have lt := big y (placed.alive hy)
      simp [Op.Far,Nat.ne_of_gt lt] at hf
    refine ⟨xs,?_,.quiet xs fresh (by simp)⟩
    cases placed with
    | active pre post eq =>
      exact .active pre (post++[x]) (by simp [eq,one,roots,List.append_assoc])
    | parked p K pre post own eq => exact .parked p K pre post (by simp [own]) eq
  | pop kids rest =>
    cases placed with
    | active pre post eq =>
      refine ⟨keep (advance false pre) xs,?_,.round pre xs post rfl eq⟩
      have output : (kids++rest.pairOff).roots=kids.roots++keep false (Forest.cons t kids rest).roots := by
        rw [roots_append,← keep_real]; rfl
      rw [eq,keep_append,keep_append] at output
      exact .active (kids.roots++keep false pre) _ (by simpa only [List.append_assoc] using output)
    | parked p K pre post own eq =>
      refine ⟨xs,?_,.quiet xs (by simp [Op.Far]) (fun _=>hidden_run ord own eq)⟩
      rcases has_cons.mp own with ⟨rfl,rfl⟩|inside|outside
      · exact .active pre (post++rest.pairOff.roots) (by simp [eq,List.append_assoc])
      · exact .parked p K pre post (by simp [inside]) eq
      · obtain ⟨U,h⟩ := rest.pairing_extends outside
        exact .parked p (K++U) pre (post++U.roots) (by simp [h])
          (by simp [eq,List.append_assoc])
  | shift prev kids Y p y =>
    let gone := one y Y
    have own0 : (prev++one p (kids++one y Y)).Has p (kids++one y Y) := by simp
    have yHidden := root_not_below ord own0 (show y∈(kids++one y Y).labels by simp [one,labels])
    have afterOrd := (Step.shift (t:=t) prev kids Y p y).ordered ord
    have yRoot : y∈(prev++one p kids++one y Y).roots := by simp [one,roots]
    cases placed with
    | active pre post eq =>
      refine ⟨xs,.active pre (post++[y]) ?_,.quiet xs ?_ (by simp)⟩
      · simp only [roots_append,one,roots] at eq ⊢
        simp only [← List.append_assoc,← eq]
      · intro z mz hf
        have yz : y=z := by simpa [Op.Far] using hf
        subst z
        exact yHidden (by rw [eq]; simp [mz])
    | parked g K pre post own eq =>
      have passive {pre' post' : List Nat} {J : Forest}
          (now : (prev++one p kids++one y Y).Has g J) (current : J.roots=pre'++xs++post') :
          ∃ys, Place (prev++one p kids++one y Y) ys ∧
              Motion t (.shift y) (prev++one p (kids++one y Y)) xs ys := by
        refine ⟨xs,.parked g J pre' post' now current,.quiet xs ?_ (by simp)⟩
        intro z mz hf
        have yz : y=z := by simpa [Op.Far] using hf
        subst z
        exact hidden_run afterOrd now current y mz yRoot
      by_cases gp : g=p
      · subst g
        have orig := has_unique ord own own0
        subst K
        simp only [roots_append,one,roots] at eq
        rcases cut_list eq empty with ⟨tail,still⟩|⟨ys,rfl,trimmed⟩
        · exact passive (J:=kids) (by simp) still
        · exact ⟨ys,.parked p kids pre [] (by simp) (by simpa using trimmed),.steal ys y rfl⟩
      · have now : (prev++one p kids++one y Y).Has g K := by
          simp only [has_append,has_one] at own ⊢
          grind
        exact passive now eq

end DequeSplay.Cohort
