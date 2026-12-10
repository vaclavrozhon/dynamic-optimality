import Std

/-!
An ordered Cartesian tree on the gaps of an integer height profile. At a node
of stamp `h`, every pair of consecutive children shares one separator of height
`h`, and all the heights inside the children are strictly smaller. An endpoint
deletion changes each strict height record to the current time and removes the
endpoint key. The residual subtrees along the extreme path specify exactly
the updated profile, including ties. `canonical_run` and `canonical_cost_run`
verify the state and total number of touched keys for an arbitrary program.
-/

namespace DequeHeights

mutual
  inductive Tree where
    | gap
    | branch (stamp : Int) (first second : Tree) (other : Children)
    deriving Repr
  inductive Children where
    | nil
    | cons (first : Tree) (rest : Children)
    deriving Repr
end

mutual
  def keys : Tree → List Int
    | .gap => []
    | .branch h a b more => keys a ++ h :: (keys b ++ suffix h more)
  def suffix (h : Int) : Children → List Int
    | .nil => []
    | .cons c cs => h :: (keys c ++ suffix h cs)
end

def residual (h : Int) (b : Tree) : Children → Tree
  | .nil => b
  | .cons c cs => .branch h b c cs

@[simp] theorem keys_residual (h : Int) (b : Tree) (cs : Children) :
    keys (residual h b cs) = keys b ++ suffix h cs := by
  cases cs <;> simp [residual, keys, suffix]

def parts : Tree → List Tree
  | .gap => []
  | .branch h a b cs => parts a ++ [residual h b cs]

def ofList : List Tree → Children
  | [] => .nil
  | a :: rest => .cons a (ofList rest)

def join (h : Int) : List Tree → Tree
  | [] => .gap
  | [a] => a
  | a :: b :: cs => .branch h a b (ofList cs)

def pop (fresh : Int) (T : Tree) : Tree := join fresh (parts T)

def scanFrom (fresh bound : Int) : List Int → List Int
  | [] => []
  | x :: xs =>
    if bound < x then fresh :: scanFrom fresh x xs
    else x :: scanFrom fresh bound xs

def scan (fresh : Int) : List Int → List Int
  | [] => []
  | x :: xs => fresh :: scanFrom fresh x xs

-- Strictly lower heights in every child give the maximum separator class.
mutual
  def Valid : Tree → Prop
    | .gap => True
    | .branch h a b cs =>
      Valid a ∧ Valid b ∧ ValidChildren cs ∧
      (∀ x ∈ keys a, x < h) ∧ (∀ x ∈ keys b, x < h) ∧ Below h cs
  def ValidChildren : Children → Prop
    | .nil => True
    | .cons c cs => Valid c ∧ ValidChildren cs
  def Below (h : Int) : Children → Prop
    | .nil => True
    | .cons c cs => (∀ x ∈ keys c, x < h) ∧ Below h cs
end

theorem scanFrom_le (fresh bound : Int) (xs : List Int)
    (hb : ∀ x ∈ xs, x ≤ bound) : scanFrom fresh bound xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≤ bound := hb x (by simp)
    simp [scanFrom, Int.not_lt.mpr hx, ih (fun y hy => hb y (by simp [hy]))]

theorem suffix_le (h : Int) (cs : Children) (hb : Below h cs) :
    ∀ x ∈ suffix h cs, x ≤ h := by
  cases cs with
  | nil => simp [suffix]
  | cons c cs =>
    rcases hb with ⟨hc,hr⟩
    intro x hx
    simp only [suffix, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h1 | h2
    · exact Int.le_refl _
    · exact Int.le_of_lt (hc _ h1)
    · exact suffix_le h cs hr _ h2

theorem scanFrom_split (fresh bound m : Int) (L R : List Int)
    (bound_lt : bound < m) (left_lt : ∀ x ∈ L, x < m)
    (right_le : ∀ x ∈ R, x ≤ m) :
    scanFrom fresh bound (L ++ m :: R) = scanFrom fresh bound L ++ fresh :: R := by
  induction L generalizing bound with
  | nil => simp [scanFrom, bound_lt, scanFrom_le fresh m R right_le]
  | cons x L ih =>
    have hx : x < m := left_lt x (by simp)
    have hl : ∀ z ∈ L, z < m := fun z hz => left_lt z (by simp [hz])
    by_cases h : bound < x
    · simp [scanFrom, h, ih x hx hl]
    · simp [scanFrom, h, ih bound bound_lt hl]

theorem scan_split (fresh m : Int) (L R : List Int)
    (left_lt : ∀ x ∈ L, x < m) (right_le : ∀ x ∈ R, x ≤ m) :
    scan fresh (L ++ m :: R) = scan fresh L ++ fresh :: R := by
  cases L with
  | nil => simp [scan, scanFrom_le fresh m R right_le]
  | cons x L =>
    have hx : x < m := left_lt x (by simp)
    have hl : ∀ z ∈ L, z < m := fun z hz => left_lt z (by simp [hz])
    simp [scan, scanFrom_split fresh x m L R hx hl right_le]

def separators (h : Int) : List Tree → List Int
  | [] => []
  | t :: ts => h :: (keys t ++ separators h ts)

theorem suffix_ofList (h : Int) (ts : List Tree) :
    suffix h (ofList ts) = separators h ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ofList, suffix, separators, ih]

theorem separators_append (h : Int) (xs ys : List Tree) :
    separators h (xs ++ ys) = separators h xs ++ separators h ys := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp [separators, ih, List.append_assoc]

theorem scan_eq_separators (fresh : Int) :
    ∀ (T : Tree), Valid T → scan fresh (keys T) = separators fresh (parts T)
  | .gap, _ => rfl
  | .branch m a b cs, hv => by
    rcases hv with ⟨va,_,_,ha,hb,hcs⟩
    have hr : ∀ z ∈ keys b ++ suffix m cs, z ≤ m := by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact Int.le_of_lt (hb z h)
      · exact suffix_le m cs hcs z h
    simp only [keys, parts, scan_split fresh m _ _ ha hr, separators_append,
      scan_eq_separators fresh a va, separators, keys_residual, List.append_nil]

theorem join_keys (fresh : Int) (ts : List Tree) :
    keys (join fresh ts) = (separators fresh ts).tail := by
  cases ts with
  | nil => rfl
  | cons a ts =>
    cases ts with
    | nil => simp [join, separators]
    | cons b ts => simp [join, keys, separators, suffix_ofList]

theorem pop_keys (fresh : Int) (T : Tree) (v : Valid T) :
    keys (pop fresh T) = (scan fresh (keys T)).tail := by
  rw [pop, join_keys, scan_eq_separators fresh T v]

end DequeHeights

namespace DequeHeights

theorem branch_le {m : Int} {a b : Tree} {cs : Children}
    (hv : Valid (.branch m a b cs)) :
    ∀ x ∈ keys (.branch m a b cs), x ≤ m := by
  rcases hv with ⟨_,_,_,ha,hb,hcs⟩
  intro x hx
  simp only [keys, List.mem_append, List.mem_cons] at hx
  rcases hx with h | rfl | h | h
  · exact Int.le_of_lt (ha _ h)
  · exact Int.le_refl _
  · exact Int.le_of_lt (hb _ h)
  · exact suffix_le m cs hcs _ h

def prepend (h : Int) : Tree → Tree
  | .gap => .branch h .gap .gap .nil
  | T@(.branch m a b cs) =>
    if h < m then .branch m (prepend h a) b cs
    else if h = m then .branch h .gap a (.cons b cs)
    else .branch h .gap T .nil

@[simp] theorem keys_prepend (h : Int) : ∀ T : Tree, keys (prepend h T) = h :: keys T
  | .gap => rfl
  | .branch m a b cs => by
    by_cases hh : h < m
    · simp [prepend, hh, keys, keys_prepend h a]
    · by_cases he : h = m
      · subst h; simp [prepend, keys, suffix]
      · simp [prepend, hh, he, keys, suffix]

theorem valid_prepend (h : Int) : ∀ T : Tree, Valid T → Valid (prepend h T)
  | .gap, _ => by simp [prepend, Valid, ValidChildren, keys, Below]
  | .branch m a b cs, v => by
    rcases v with ⟨va,vb,vcs,ha,hb,hcs⟩
    by_cases hh : h < m
    · simp only [prepend, hh, ite_true, Valid, keys_prepend]
      exact ⟨valid_prepend h a va, vb,vcs, by simpa using And.intro hh ha, hb,hcs⟩
    · by_cases he : h = m
      · subst h
        simp only [prepend, Int.lt_irrefl, ite_false, ite_true, Valid, ValidChildren, Below,
          keys, List.not_mem_nil, false_implies, implies_true, true_and]
        exact ⟨va, ⟨vb,vcs⟩, ha,hb,hcs⟩
      · have lt : m < h := by omega
        simp only [prepend, hh, he, ite_false]
        refine ⟨True.intro, ⟨va,vb,vcs,ha,hb,hcs⟩, True.intro, ?_, ?_, True.intro⟩
        · simp [keys]
        · intro x hx
          exact Int.lt_of_le_of_lt (branch_le ⟨va,vb,vcs,ha,hb,hcs⟩ x hx) lt

def build : List Int → Tree
  | [] => .gap
  | h :: xs => prepend h (build xs)

@[simp] theorem keys_build (xs : List Int) : keys (build xs) = xs := by
  induction xs <;> simp_all [build, keys]

theorem valid_build (xs : List Int) : Valid (build xs) := by
  induction xs with
  | nil => trivial
  | cons h xs ih => exact valid_prepend h _ ih

theorem residual_valid {h : Int} {b : Tree} {cs : Children}
    (vb : Valid b) (vc : ValidChildren cs) (hb : ∀ x ∈ keys b, x < h)
    (hc : Below h cs) : Valid (residual h b cs) := by
  cases cs with
  | nil => exact vb
  | cons c cs => exact ⟨vb,vc.1,vc.2,hb,hc.1,hc.2⟩

theorem parts_valid : ∀ (T : Tree), Valid T → ∀ p ∈ parts T, Valid p
  | .gap, _ => by simp [parts]
  | .branch m a b cs, v => by
    rcases v with ⟨va,vb,vc,_,hb,hc⟩
    intro p hp
    simp only [parts, List.mem_append, List.mem_singleton] at hp
    rcases hp with h | rfl
    · exact parts_valid a va p h
    · exact residual_valid vb vc hb hc

theorem parts_keys : ∀ (T : Tree), ∀ p ∈ parts T, ∀ x ∈ keys p, x ∈ keys T
  | .gap => by simp [parts]
  | .branch m a b cs => by
    intro p hp x hx
    simp only [parts, List.mem_append, List.mem_singleton] at hp
    simp only [keys, List.mem_append, List.mem_cons]
    rcases hp with hp | rfl
    · exact Or.inl (parts_keys a p hp x hx)
    · exact Or.inr (Or.inr (by simpa using hx))

theorem validChildren_ofList (ts : List Tree) (hv : ∀ t ∈ ts, Valid t) :
    ValidChildren (ofList ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨hv t (by simp), ih (fun x hx => hv x (by simp [hx]))⟩

theorem below_ofList (h : Int) (ts : List Tree) (hb : ∀ t ∈ ts, ∀ x ∈ keys t, x < h) :
    Below h (ofList ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨hb t (by simp), ih (fun x hx => hb x (by simp [hx]))⟩

theorem valid_join (h : Int) (ts : List Tree)
    (hv : ∀ t ∈ ts, Valid t) (hb : ∀ t ∈ ts, ∀ x ∈ keys t, x < h) :
    Valid (join h ts) := by
  cases ts with
  | nil => trivial
  | cons a ts =>
    cases ts with
    | nil => exact hv a (by simp)
    | cons b cs =>
      exact ⟨hv a (by simp),hv b (by simp),validChildren_ofList cs (fun t ht => hv t (by simp [ht])),
        hb a (by simp),hb b (by simp),below_ofList h cs (fun t ht => hb t (by simp [ht]))⟩

theorem valid_pop {h : Int} {T : Tree} (v : Valid T) (fresh : ∀ x ∈ keys T, x < h) :
    Valid (pop h T) :=
  valid_join h (parts T) (parts_valid T v) (fun p hp x hx => fresh x (parts_keys T p hp x hx))

end DequeHeights

namespace DequeHeights

theorem count_separators (h : Int) (ts : List Tree) (hb : ∀ t ∈ ts, h ∉ keys t) :
    (separators h ts).count h = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h₁ := List.count_eq_zero_of_not_mem (hb t (by simp))
    have h₂ := ih (fun t ht => hb t (by simp [ht]))
    simp [separators,h₁,h₂]

theorem scan_cost {h : Int} {T : Tree} (v : Valid T) (fresh : ∀ x ∈ keys T, x < h) :
    (scan h (keys T)).count h = (parts T).length := by
  rw [scan_eq_separators h T v, count_separators]
  intro p hp hbad
  exact Int.lt_irrefl h (fresh h (parts_keys T p hp h hbad))

def Children.toList : Children → List Tree
  | .nil => []
  | .cons a cs => a :: cs.toList

@[simp] theorem separators_toList (h : Int) : ∀ cs : Children, separators h cs.toList = suffix h cs
  | .nil => rfl
  | .cons a cs => by simp [Children.toList, separators, suffix, separators_toList h cs]

theorem intercalate_rest (h : Int) (t : Tree) (ts : List Tree) :
    [h].intercalate ((t :: ts).map keys) = keys t ++ separators h ts := by
  induction ts generalizing t with
  | nil => simp [separators]
  | cons u ts ih => simp [separators]; exact ih u

theorem keys_join_intercalate (h : Int) (ts : List Tree) :
    keys (join h ts) = [h].intercalate (ts.map keys) := by
  cases ts with
  | nil => rfl
  | cons a ts =>
    rw [intercalate_rest]
    cases ts with
    | nil => simp [join, separators]
    | cons b bs => simp [join, keys, separators, suffix_ofList]

theorem intercalate_snoc (sep : List Int) (a : List Int) (as : List (List Int)) (b : List Int) :
    sep.intercalate ((a :: as) ++ [b]) = sep.intercalate (a :: as) ++ sep ++ b := by
  induction as generalizing a with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, List.intercalate_cons_cons, List.append_assoc] at *
    exact congrArg (fun z => a ++ (sep ++ z)) (ih c)

theorem reverse_layout (h : Int) (xs : List (List Int)) :
    [h].intercalate ((xs.map List.reverse).reverse) = ([h].intercalate xs).reverse := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have hn : ((b :: bs).map List.reverse).reverse ≠ [] := by simp
      rw [List.map_cons, List.reverse_cons]
      cases he : ((b :: bs).map List.reverse).reverse with
      | nil => contradiction
      | cons c cs =>
        rw [intercalate_snoc]
        rw [← he, ih]
        simp [List.append_assoc]

mutual
  def mirror : Tree → Tree
    | .gap => .gap
    | .branch h a b cs => join h ((mirrorChildren cs).reverse ++ [mirror b, mirror a])
  def mirrorChildren : Children → List Tree
    | .nil => []
    | .cons t cs => mirror t :: mirrorChildren cs
end

mutual
  theorem mirror_keys : ∀ T : Tree, keys (mirror T) = (keys T).reverse
    | .gap => rfl
    | .branch h a b cs => by
      have orig : keys (.branch h a b cs) = [h].intercalate ((a :: b :: cs.toList).map keys) := by
        rw [intercalate_rest]; simp [keys, separators]
      rw [mirror, keys_join_intercalate, orig, ← reverse_layout]
      simp [List.map_reverse, mirrorChildren_keys cs, mirror_keys b, mirror_keys a,
        List.map_map, Function.comp_def]
  theorem mirrorChildren_keys : ∀ cs : Children,
      (mirrorChildren cs).map keys = (cs.toList.map keys).map List.reverse
    | .nil => rfl
    | .cons t cs => by simp [mirrorChildren, Children.toList, mirror_keys t, mirrorChildren_keys cs]
end

end DequeHeights

namespace DequeHeights

theorem below_mirrorChildren (h : Int) : ∀ (cs : Children), Below h cs →
    ∀ t ∈ mirrorChildren cs, ∀ x ∈ keys t, x < h
  | .nil, _ => by simp [mirrorChildren]
  | .cons t ts, v => by
    intro k hk x hx
    simp only [mirrorChildren, List.mem_cons] at hk
    rcases hk with rfl | hk
    · rw [mirror_keys, List.mem_reverse] at hx
      exact v.1 _ hx
    · exact below_mirrorChildren h ts v.2 k hk x hx

mutual
  theorem valid_mirror : ∀ (T : Tree), Valid T → Valid (mirror T)
    | .gap, _ => trivial
    | .branch h a b cs, hv => by
      rcases hv with ⟨va,vb,vc,ha,hb,hc⟩
      apply valid_join
      · intro t ht
        simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with mt | rfl | rfl
        · exact valid_mirrorChildren cs vc t mt
        · exact valid_mirror b vb
        · exact valid_mirror a va
      · intro t ht x hx
        simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with mt | rfl | rfl
        · exact below_mirrorChildren h cs hc t mt x hx
        · exact hb x (by simpa [mirror_keys] using hx)
        · exact ha x (by simpa [mirror_keys] using hx)
  theorem valid_mirrorChildren : ∀ cs : Children, ValidChildren cs →
      ∀ t ∈ mirrorChildren cs, Valid t
    | .nil, _ => by simp [mirrorChildren]
    | .cons t ts, hv => by
      intro x hx
      simp only [mirrorChildren, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact valid_mirror t hv.1
      · exact valid_mirrorChildren ts hv.2 x hx
end

def popRight (fresh : Int) (T : Tree) : Tree := mirror (pop fresh (mirror T))

theorem popRight_keys (fresh : Int) (T : Tree) (v : Valid T) :
    keys (popRight fresh T) = ((scan fresh (keys T).reverse).tail).reverse := by
  simp only [popRight, mirror_keys, pop_keys fresh _ (valid_mirror T v)]

theorem valid_popRight {h : Int} {T : Tree} (v : Valid T) (fresh : ∀ x ∈ keys T, x < h) :
    Valid (popRight h T) := by
  apply valid_mirror
  apply valid_pop (valid_mirror T v)
  simpa only [mirror_keys, List.mem_reverse] using fresh

theorem scan_cost_right {h : Int} {T : Tree} (v : Valid T) (fresh : ∀ x ∈ keys T, x < h) :
    (scan h (keys T).reverse).count h = (parts (mirror T)).length := by
  rw [← mirror_keys]
  apply scan_cost (valid_mirror T v)
  simpa only [mirror_keys, List.mem_reverse] using fresh

def pushLeft (fresh : Int) (T : Tree) : Tree := .branch fresh .gap T .nil
def pushRight (fresh : Int) (T : Tree) : Tree := .branch fresh T .gap .nil

@[simp] theorem pushLeft_keys (h : Int) (T : Tree) : keys (pushLeft h T) = h :: keys T := by
  simp [pushLeft, keys, suffix]

@[simp] theorem pushRight_keys (h : Int) (T : Tree) : keys (pushRight h T) = keys T ++ [h] := by
  simp [pushRight, keys, suffix]

theorem valid_pushLeft {h : Int} {T : Tree} (v : Valid T) (fresh : ∀ x ∈ keys T, x < h) :
    Valid (pushLeft h T) :=
  ⟨True.intro, v, True.intro, by simp [keys], fresh, True.intro⟩

theorem valid_pushRight {h : Int} {T : Tree} (v : Valid T) (fresh : ∀ x ∈ keys T, x < h) :
    Valid (pushRight h T) :=
  ⟨v, True.intro, True.intro, fresh, by simp [keys], True.intro⟩

end DequeHeights

namespace DequeHeights

mutual
  def nodes : Tree → Nat
    | .gap => 1
    | .branch _ a b cs => 1 + nodes a + nodes b + childNodes cs
  def childNodes : Children → Nat
    | .nil => 0
    | .cons c cs => nodes c + childNodes cs
end

mutual
  theorem nodes_le_keys : ∀ T : Tree, nodes T ≤ 2 * (keys T).length + 1
    | .gap => by decide
    | .branch m a b cs => by
      have va := nodes_le_keys a
      have vb := nodes_le_keys b
      have vc := childNodes_le_suffix m cs
      simp only [nodes, keys, List.length_append, List.length_cons]
      omega
  theorem childNodes_le_suffix (m : Int) : ∀ cs : Children,
      childNodes cs ≤ 2 * (suffix m cs).length
    | .nil => by simp [childNodes, suffix]
    | .cons c cs => by
      have v := nodes_le_keys c
      have vc := childNodes_le_suffix m cs
      simp only [childNodes, suffix, List.length_cons, List.length_append]
      omega
end

theorem initial_nodes (xs : List Int) : nodes (build xs) ≤ 2 * xs.length + 1 := by
  simpa using nodes_le_keys (build xs)

inductive Operation where
  | pushL | pushR | popL | popR
  deriving Repr, DecidableEq

def heightStep (t : Int) (op : Operation) (xs : List Int) : List Int :=
  match op with
  | .pushL => t :: xs
  | .pushR => xs ++ [t]
  | .popL => (scan t xs).tail
  | .popR => ((scan t xs.reverse).tail).reverse

def treeStep (t : Int) (op : Operation) (T : Tree) : Tree :=
  match op with
  | .pushL => pushLeft t T
  | .pushR => pushRight t T
  | .popL => pop t T
  | .popR => popRight t T

theorem step_keys (t : Int) (op : Operation) (T : Tree) (v : Valid T) :
    keys (treeStep t op T) = heightStep t op (keys T) := by
  cases op <;> simp [treeStep, heightStep, pop_keys _ _ v, popRight_keys _ _ v]

theorem valid_step {t : Int} (op : Operation) {T : Tree} (v : Valid T)
    (fresh : ∀ x ∈ keys T, x < t) : Valid (treeStep t op T) := by
  cases op with
  | pushL => exact valid_pushLeft v fresh
  | pushR => exact valid_pushRight v fresh
  | popL => exact valid_pop v fresh
  | popR => exact valid_popRight v fresh

abbrev Program := List (Int × Operation)

def heightRun (xs : List Int) : Program → List Int
  | [] => xs
  | (t,op) :: rest => heightRun (heightStep t op xs) rest

def treeRun (T : Tree) : Program → Tree
  | [] => T
  | (t,op) :: rest => treeRun (treeStep t op T) rest

def Fresh (xs : List Int) : Program → Prop
  | [] => True
  | (t,op) :: rest => (∀ x ∈ xs, x < t) ∧ Fresh (heightStep t op xs) rest

theorem run_keys (T : Tree) (P : Program) (v : Valid T) (fresh : Fresh (keys T) P) :
    keys (treeRun T P) = heightRun (keys T) P := by
  induction P generalizing T with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨t,op⟩
    rcases fresh with ⟨f,fs⟩
    simpa only [treeRun,heightRun,step_keys t op T v] using
      (ih (treeStep t op T) (valid_step op v f) (by simpa only [step_keys t op T v] using fs))

theorem canonical_run (xs : List Int) (P : Program) (fresh : Fresh xs P) :
    keys (treeRun (build xs) P) = heightRun xs P := by
  simpa using run_keys (build xs) P (valid_build xs) (by simpa using fresh)

end DequeHeights

namespace DequeHeights

@[simp] theorem toList_ofList : ∀ ts : List Tree, (ofList ts).toList = ts
  | [] => rfl
  | t :: ts => by simp [ofList, Children.toList, toList_ofList ts]

@[simp] theorem ofList_toList : ∀ cs : Children, ofList cs.toList = cs
  | .nil => rfl
  | .cons t cs => by simp [ofList, Children.toList, ofList_toList cs]

theorem mirrorChildren_eq_map : ∀ cs : Children, mirrorChildren cs = cs.toList.map mirror
  | .nil => rfl
  | .cons t cs => by simp [mirrorChildren, Children.toList, mirrorChildren_eq_map cs]

theorem mirror_join (h : Int) (ts : List Tree) :
    mirror (join h ts) = join h ((ts.map mirror).reverse) := by
  cases ts with
  | nil => rfl
  | cons a ts =>
    cases ts with
    | nil => rfl
    | cons b cs => simp [join, mirror, mirrorChildren_eq_map]

mutual
  @[simp] theorem mirror_mirror : ∀ T : Tree, mirror (mirror T) = T
    | .gap => rfl
    | .branch h a b cs => by
      rw [mirror, mirror_join]
      simp only [List.map_append, List.reverse_append, List.map_reverse,
        List.reverse_reverse, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append,
        mirror_mirror a, mirror_mirror b, mirrorChildren_eq_map, mirrorChildren_double cs]
      simp [join]
  theorem mirrorChildren_double : ∀ cs : Children, (cs.toList.map mirror).map mirror = cs.toList
    | .nil => rfl
    | .cons t cs => by
      simp only [Children.toList, List.map_cons, mirror_mirror t, mirrorChildren_double cs]
end

end DequeHeights

namespace DequeHeights

theorem build_append (L R : List Int) :
    build (L ++ R) = L.foldr prepend (build R) := by
  induction L <;> simp_all [build]

theorem fold_gap (L : List Int) : L.foldr prepend .gap = build L := by
  simpa only [List.append_nil, build] using (build_append L []).symm

theorem fold_below (m : Int) (a b : Tree) (cs : Children) (L : List Int)
    (lb : ∀ x ∈ L, x < m) :
    L.foldr prepend (.branch m a b cs) = .branch m (L.foldr prepend a) b cs := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    have iz := ih (fun x hx => lb x (by simp [hx]))
    simp only [List.foldr_cons, iz, prepend, lb z (by simp), ite_true]

theorem prepend_above (m : Int) (T : Tree) (lt : ∀ x ∈ keys T, x < m) :
    prepend m T = .branch m .gap T .nil := by
  cases T with
  | gap => rfl
  | branch n a b cs =>
    have hn : n < m := lt n (by simp [keys])
    have hn' : ¬ m < n := by omega
    have hn'' : m ≠ n := by omega
    simp [prepend,hn',hn'']

theorem build_at_separator (m : Int) (b : Tree) (cs : Children)
    (ib : build (keys b) = b)
    (ic : ∀ t ∈ cs.toList, build (keys t) = t)
    (hb : ∀ x ∈ keys b, x < m) (hc : Below m cs) :
    build (m :: (keys b ++ suffix m cs)) = .branch m .gap b cs := by
  cases cs with
  | nil => simpa [build,suffix,ib] using (prepend_above m b hb)
  | cons c cs =>
    have i₁ := ic c (by simp [Children.toList])
    have i₂ : ∀ t ∈ cs.toList, build (keys t) = t := fun t ht => ic t (by simp [Children.toList,ht])
    have inner := build_at_separator m c cs i₁ i₂ hc.1 hc.2
    simp only [build, suffix] at ⊢
    rw [build_append,inner,fold_below m .gap c cs (keys b) hb,fold_gap,ib]
    simp [prepend]

mutual
  theorem build_keys : ∀ T : Tree, Valid T → build (keys T) = T
    | .gap, _ => rfl
    | .branch m a b cs, v => by
      rcases v with ⟨va,vb,vc,ha,hb,hc⟩
      have root := build_at_separator m b cs (build_keys b vb) (build_keys_children cs vc) hb hc
      simp only [keys]
      rw [build_append,root,fold_below m .gap b cs (keys a) ha,fold_gap,build_keys a va]
  theorem build_keys_children : ∀ cs : Children, ValidChildren cs →
      ∀ t ∈ cs.toList, build (keys t) = t
    | .nil, _ => by simp [Children.toList]
    | .cons t cs, v => by
      have tOk := build_keys t v.1
      have csOk := build_keys_children cs v.2
      intro u hu
      simp only [Children.toList,List.mem_cons] at hu
      rcases hu with he | hu
      · simpa [he] using tOk
      · exact csOk u hu
end

theorem valid_ext {T U : Tree} (t : Valid T) (u : Valid U) (eq : keys T = keys U) : T = U := by
  rw [← build_keys T t, ← build_keys U u, eq]

end DequeHeights

namespace DequeHeights

/-- Each inserted key is touched once. Each deleted endpoint and every strict
    running record visible from it receives the fresh time. -/
def heightCost (t : Int) (op : Operation) (xs : List Int) : Nat :=
  match op with
  | .pushL | .pushR => 1
  | .popL => (scan t xs).count t
  | .popR => (scan t xs.reverse).count t

/-- Each nonempty group of siblings on the extreme path contributes one touch. -/
def treeCost (op : Operation) (T : Tree) : Nat :=
  match op with
  | .pushL | .pushR => 1
  | .popL => (parts T).length
  | .popR => (parts (mirror T)).length

theorem step_cost (t : Int) (op : Operation) (T : Tree)
    (v : Valid T) (fresh : ∀ x ∈ keys T, x < t) :
    heightCost t op (keys T) = treeCost op T := by
  cases op with
  | pushL | pushR => rfl
  | popL => exact scan_cost v fresh
  | popR => exact scan_cost_right v fresh

def heightRunCost (xs : List Int) : Program → Nat
  | [] => 0
  | (t, op) :: rest => heightCost t op xs + heightRunCost (heightStep t op xs) rest

def treeRunCost (T : Tree) : Program → Nat
  | [] => 0
  | (t, op) :: rest => treeCost op T + treeRunCost (treeStep t op T) rest

theorem run_cost (T : Tree) (P : Program) (v : Valid T) (fresh : Fresh (keys T) P) :
    heightRunCost (keys T) P = treeRunCost T P := by
  induction P generalizing T with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨t,op⟩
    rcases fresh with ⟨f,fs⟩
    have step := step_keys t op T v
    have tailFresh : Fresh (keys (treeStep t op T)) rest := by rwa [step]
    simpa only [heightRunCost, treeRunCost, step_cost t op T v f, step] using
      congrArg (fun k => treeCost op T + k) (ih (treeStep t op T) (valid_step op v f) tailFresh)

theorem canonical_cost_run (xs : List Int) (P : Program) (fresh : Fresh xs P) :
    heightRunCost xs P = treeRunCost (build xs) P := by
  simpa using run_cost (build xs) P (valid_build xs) (by simpa using fresh)

end DequeHeights
