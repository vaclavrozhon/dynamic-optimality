import Std

/-! Projecting total extreme path compressions through dead and unary vertices.

Child lists are always stored in ordinary left-to-right order. A frame along an
extreme path stores the off-path children in order *away from the served end*.
A list of frames is read from the served leaf upward toward the root.
-/

namespace Ghosts

inductive Side where | left | right
  deriving DecidableEq, Repr

inductive Raw (α : Type) where
  | gap (g : α)
  | node (children : List (Raw α))
  deriving Repr, Inhabited

/-- Compact projected trees have no empty or unary branch vertices. -/
inductive View (α : Type) where
  | gap (g : α)
  | branch (first second : View α) (tail : List (View α))
  deriving Repr

def orient (s : Side) (xs : List α) : List α :=
  match s with | .left => xs | .right => xs.reverse

@[simp] theorem orient_orient (s : Side) (xs : List α) :
    orient s (orient s xs) = xs := by
  cases s <;> simp [orient]

/-- Prune an empty root, suppress a unary root, retain every genuine branch. -/
def pack : List (View α) → Option (View α)
  | [] => none
  | [a] => some a
  | a :: b :: tail => some (.branch a b tail)

mutual
  def project : Raw α → Option (View α)
    | .gap g => some (.gap g)
    | .node xs => pack (projectForest xs)
  def projectForest : List (Raw α) → List (View α)
    | [] => []
    | t :: ts => (project t).toList ++ projectForest ts
end

@[simp] theorem projectForest_eq (xs : List (Raw α)) :
    projectForest xs = xs.filterMap project := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : project x <;> simp [projectForest, ih, h]

@[simp] theorem filterMap_orient (s : Side) (f : α → Option β) (xs : List α) :
    (orient s xs).filterMap f = orient s (xs.filterMap f) := by
  cases s <;> simp [orient, List.filterMap_reverse]

/-- Rebuild a physical tree with a specified extreme leaf/core. -/
def plug (s : Side) (core : Raw α) : List (List (Raw α)) → Raw α
  | [] => core
  | siblings :: rest => plug s (.node (orient s (core :: siblings))) rest

/-- Every old path vertex survives as a separate residual child of the fresh
root. The origin gap, made another extreme child by compression, is then
deleted. No old vertex is suppressed by this physical operation. -/
def rawAfter (s : Side) (frames : List (List (Raw α))) : Raw α :=
  .node (orient s (frames.map (fun xs => Raw.node (orient s xs))))

/-- Independent recursive specification of compact-tree surgery.
A gap contributes nothing. Each genuine branch combines its untouched off-path
children into one residual, after removing the separator nearest the served end.
The result enumerates residual subtrees from bottom to top.
-/
inductive Parts (s : Side) : View α → α → List (View α) → Prop where
  | gap (g : α) : Parts s (.gap g) g []
  | branch {child top residual : View α} {g : α} {below : List (View α)}
      (sibling : View α) (more : List (View α))
      (childParts : Parts s child g below)
      (oldBranch : pack (orient s (child :: sibling :: more)) = some top)
      (newResidual : pack (orient s (sibling :: more)) = some residual) :
      Parts s top g (below ++ [residual])

def CanonicalPop (s : Side) (before : View α) (g : α)
    (after : Option (View α)) : Prop :=
  ∃ below, Parts s before g below ∧ pack (orient s below) = after

@[simp] theorem pack_eq_none_iff (xs : List (View α)) :
    pack xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [pack]
  | cons a xs => cases xs <;> simp [pack]

@[simp] theorem orient_eq_nil_iff (s : Side) (xs : List α) :
    orient s xs = [] ↔ xs = [] := by
  cases s <;> simp [orient]

@[simp] theorem orient_nil (s : Side) : orient s ([] : List α) = [] := by cases s <;> rfl

@[simp] theorem orient_singleton (s : Side) (x : α) :
    orient s [x] = [x] := by cases s <;> rfl

private theorem pack_orient_nonempty (s : Side) (a : View α) (xs : List (View α)) :
    ∃ v, pack (orient s (a :: xs)) = some v := by
  generalize he : pack (orient s (a :: xs)) = x
  cases x with
  | none => simp at he
  | some z => exact ⟨z, rfl⟩

/-- Collect exactly the normalized nonempty physical residuals. -/
def residuals (s : Side) (frames : List (List (Raw α))) : List (View α) :=
  frames.filterMap (fun ss => pack (orient s (ss.filterMap project)))

@[simp] theorem project_rawAfter (s : Side) (frames : List (List (Raw α))) :
    project (rawAfter s frames) = pack (orient s (residuals s frames)) := by
  simp [rawAfter, project, List.filterMap_map, Function.comp_def, residuals]

private theorem plug_parts (s : Side) (frames : List (List (Raw α))) (core : Raw α)
    (v : View α) (g : α) (below : List (View α)) (hc : project core = some v)
    (hp : Parts s v g below) :
    ∃ top, project (plug s core frames) = some top ∧
      Parts s top g (below ++ residuals s frames) := by
  induction frames generalizing core v below with
  | nil => exact ⟨v, hc, by simpa [residuals] using hp⟩
  | cons ss fs ih =>
    have step : project (.node (orient s (core :: ss))) =
        pack (orient s (v :: ss.filterMap project)) := by
      simp [project, hc]
    cases he : ss.filterMap project with
    | nil =>
      have hcore : project (.node (orient s (core :: ss))) = some v := by
        simpa [he, pack] using step
      obtain ⟨top, ht, hparts⟩ := ih _ _ below hcore hp
      exact ⟨top, ht, by simpa [residuals, he, List.filterMap_cons, pack] using hparts⟩
    | cons a as =>
      obtain ⟨q, hq⟩ := pack_orient_nonempty s a as
      obtain ⟨w, hw⟩ := pack_orient_nonempty s v (a :: as)
      have hcore : project (.node (orient s (core :: ss))) = some w := by
        simpa [he, hw] using step
      have hparts := Parts.branch a as hp hw hq
      obtain ⟨top, ht, htop⟩ := ih _ _ _ hcore hparts
      exact ⟨top, ht, by simpa [residuals, he, hq, List.append_assoc] using htop⟩

/-- For either end and arbitrary raw off-path subtrees, full compression of a
live extreme gap to a fresh root followed by its physical deletion has exactly
the compact-tree pop result. -/
theorem project_pop (s : Side) (frames : List (List (Raw α))) (g : α) :
    ∃ before, project (plug s (.gap g) frames) = some before ∧
      CanonicalPop s before g (project (rawAfter s frames)) := by
  obtain ⟨v, hv, hparts⟩ := plug_parts s frames (.gap g) (.gap g) g [] (by rfl) (.gap g)
  exact ⟨v, hv, residuals s frames, by simpa using hparts, (project_rawAfter ..).symm⟩

def View.children : View α → List (View α)
  | .gap _ => []
  | .branch a b ts => a :: b :: ts

@[simp] theorem orient_length (s : Side) (xs : List α) :
    (orient s xs).length = xs.length := by cases s <;> simp [orient]

private theorem children_of_packed (xs : List (View α)) (v : View α)
    (len : 2 ≤ xs.length) (h : pack xs = some v) : v.children = xs := by
  cases xs with
  | nil => simp at len
  | cons x xs =>
    cases xs with
    | nil => simp at len
    | cons y ys => simpa [pack, View.children] using congrArg (fun o => o.map View.children) h.symm

private theorem old_children {s : Side} {a b v : View α} {xs : List (View α)}
    (h : pack (orient s (a :: b :: xs)) = some v) :
    orient s v.children = a :: b :: xs := by
  rw [children_of_packed _ _ (by simp) h, orient_orient]

/-- Compact-tree pop pays a unique serving gap and yields a unique residual
list, independent of all choices in the relational specification. -/
theorem Parts.functional {s : Side} {v : View α} {g h : α} {rs qs : List (View α)}
    (p : Parts s v g rs) (q : Parts s v h qs) : g = h ∧ rs = qs := by
  induction p generalizing h qs with
  | gap g =>
    cases q with
    | gap => simp
    | branch b xs _ hb _ => simpa [View.children] using old_children hb
  | @branch child top residual g below b xs p hb hr ih =>
    cases q with
    | gap => simpa [View.children] using old_children hb
    | @branch child' _ residual' h below' b' xs' q hb' hr' =>
      have chips := (old_children hb).symm.trans (old_children hb')
      obtain ⟨rfl, rfl, rfl⟩ := List.cons.inj chips |>.imp_right List.cons.inj
      obtain ⟨rfl, rfl⟩ := ih q
      obtain rfl : residual = residual' := Option.some.inj (hr.symm.trans hr')
      exact ⟨rfl, rfl⟩

theorem CanonicalPop.functional {s : Side} {v : View α} {g h : α}
    {a b : Option (View α)} (p : CanonicalPop s v g a) (q : CanonicalPop s v h b) :
    g = h ∧ a = b := by
  obtain ⟨rs, pr, rfl⟩ := p
  obtain ⟨qs, pq, rfl⟩ := q
  obtain ⟨rfl, rfl⟩ := pr.functional pq
  exact ⟨rfl, rfl⟩

/-- The depth of the projected serving gap is the number of residual groups.
Each group accounts for a distinct physical path vertex. -/
theorem compact_depth_le (s : Side) (fs : List (List (Raw α))) :
    (residuals s fs).length ≤ fs.length := List.length_filterMap_le .. 

@[simp] theorem plug_append (s : Side) (t : Raw α) (fs gs : List (List (Raw α))) :
    plug s t (fs ++ gs) = plug s (plug s t fs) gs := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih => exact ih _

private theorem project_plug_congr (s : Side) (fs : List (List (Raw α)))
    {x y : Raw α} (h : project x = project y) :
    project (plug s x fs) = project (plug s y fs) := by
  induction fs generalizing x y with
  | nil => exact h
  | cons f fs ih =>
    apply ih
    simp [project, List.filterMap_cons, h]

/-- Delete one current physical extreme leaf that has no live gap. Its parent
is still present and may itself become a ghost. -/
inductive Peel (s : Side) : Raw α → Raw α → Prop where
  | step (siblings : List (Raw α)) (rest : List (List (Raw α))) :
    Peel s (plug s (.node (orient s (.node [] :: siblings))) rest)
           (plug s (.node (orient s siblings)) rest)

theorem Peel.project_eq (s : Side) {t u : Raw α} (h : Peel s t u) :
    project t = project u := by
  cases h with
  | step ss fs =>
    apply project_plug_congr
    simp [project, pack]

inductive Peels (s : Side) : Raw α → Raw α → Prop where
  | refl (t) : Peels s t t
  | cons {t u v} : Peel s t u → Peels s u v → Peels s t v

theorem Peels.project_eq (s : Side) {t u : Raw α} (h : Peels s t u) :
    project t = project u := by
  induction h with
  | refl => rfl
  | cons p _ ih => exact (p.project_eq s).trans ih

mutual
  /-- Number of physical vertices, counting all ghosts. -/
  def weight : Raw α → Nat
    | .gap _ => 1
    | .node xs => 1 + forestWeight xs
  def forestWeight : List (Raw α) → Nat
    | [] => 0
    | x :: xs => weight x + forestWeight xs
end

@[simp] theorem forestWeight_eq (xs : List (Raw α)) :
    forestWeight xs = (xs.map weight).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [forestWeight, ih]

@[simp] theorem forestWeight_orient (s : Side) (xs : List (Raw α)) :
    forestWeight (orient s xs) = forestWeight xs := by
  cases s <;> simp [orient, List.map_reverse]

private theorem weight_wrap (s : Side) (x : Raw α) (xs : List (Raw α)) :
    weight (.node (orient s (x :: xs))) = 1 + (weight x + forestWeight xs) := by
  rw [weight, forestWeight_orient, forestWeight]

private theorem weight_plug_add (s : Side) (fs : List (List (Raw α)))
    {x y : Raw α} (h : weight x + k = weight y) :
    weight (plug s x fs) + k = weight (plug s y fs) := by
  induction fs generalizing x y with
  | nil => exact h
  | cons f fs ih =>
    apply ih
    rw [weight_wrap, weight_wrap]
    omega

/-- Each legal ghost peel destroys exactly one physical vertex. -/
theorem Peel.weight (s : Side) {t u : Raw α} (h : Peel s t u) :
    Ghosts.weight u + 1 = Ghosts.weight t := by
  cases h with
  | step ss fs =>
    apply weight_plug_add
    rw [weight_wrap]
    rw [Ghosts.weight, forestWeight_orient, Ghosts.weight, forestWeight]
    omega

@[simp] private theorem mem_orient (s : Side) (x : α) (xs : List α) :
    x ∈ orient s xs ↔ x ∈ xs := by cases s <;> simp [orient]

/-- Every ordered tree has at either end a unique physical path terminating
at a live gap or at an empty-branch ghost. This lemma only needs existence. -/
private theorem extreme_path (s : Side) (t : Raw α) :
    (∃ g fs, t = plug s (.gap g) fs) ∨ (∃ fs, t = plug s (.node []) fs) := by
  cases t with
  | gap g => exact Or.inl ⟨g, [], rfl⟩
  | node cs =>
    cases hc : orient s cs with
    | nil =>
      have he := (orient_eq_nil_iff s cs).mp hc
      exact Or.inr ⟨[], by subst cs; rfl⟩
    | cons h tail =>
      have hin : h ∈ cs := (mem_orient s h cs).mp (by simp [hc])
      have sm : sizeOf h < sizeOf (Raw.node cs) :=
        Nat.lt_trans (List.sizeOf_lt_of_mem hin) (by simp +arith)
      have back : orient s (h :: tail) = cs := by rw [← hc, orient_orient]
      rcases extreme_path s h with ⟨g, fs, hf⟩ | ⟨fs, hf⟩
      · exact Or.inl ⟨g, fs ++ [tail], by rw [plug_append, ← hf]; simp [plug, back]⟩
      · exact Or.inr ⟨fs ++ [tail], by rw [plug_append, ← hf]; simp [plug, back]⟩
termination_by sizeOf t

/-- Every raw tree with at least one projected live gap admits a finite
sequence of actual end-leaf deletions exposing an actual extreme live gap. -/
theorem expose (s : Side) (t : Raw α) (ht : project t ≠ none) :
    ∃ g fs, Peels s t (plug s (.gap g) fs) := by
  rcases extreme_path s t with ⟨g, fs, he⟩ | ⟨fs, he⟩
  · exact ⟨g, fs, he ▸ .refl _⟩
  cases fs with
  | nil => simp [he, plug, project, pack] at ht
  | cons ss rest =>
    let u := plug s (.node (orient s ss)) rest
    have hp : Peel s t u := he ▸ Peel.step ss rest
    have hu : project u ≠ none := by rwa [← hp.project_eq s]
    have sm : weight u < weight t := by have := hp.weight s; omega
    obtain ⟨g, fs, hfs⟩ := expose s u hu
    exact ⟨g, fs, .cons hp hfs⟩
termination_by weight t

/-- Complete projection result, without any premise about existing extreme
ghosts, unary chains, or the position of ghosts interior to the raw tree. -/
theorem project_pop_any (s : Side) (t : Raw α) (v : View α) (ht : project t = some v) :
    ∃ g fs, Peels s t (plug s (.gap g) fs) ∧
      CanonicalPop s v g (project (rawAfter s fs)) ∧
      (residuals s fs).length ≤ fs.length := by
  obtain ⟨g, fs, hp⟩ := expose s t (by simp [ht])
  obtain ⟨w, hw, hc⟩ := project_pop s fs g
  obtain rfl : v = w := Option.some.inj ((ht.symm.trans (hp.project_eq s)).trans hw)
  exact ⟨g, fs, hp, hc, compact_depth_le ..⟩

/-- Integration interface: the exact residual list is determined by an
independent compact-tree traversal and injects its depth into the raw path. -/
theorem project_pop_parts_any (s : Side) (t : Raw α) (v : View α)
    (ht : project t = some v) :
    ∃ g fs, Peels s t (plug s (.gap g) fs) ∧
      Parts s v g (residuals s fs) ∧ (residuals s fs).length ≤ fs.length := by
  obtain ⟨g, fs, hp⟩ := expose s t (by simp [ht])
  obtain ⟨w, hw, hparts⟩ := plug_parts s fs (.gap g) (.gap g) g [] (by rfl) (.gap g)
  obtain rfl : v = w := Option.some.inj ((ht.symm.trans (hp.project_eq s)).trans hw)
  exact ⟨g, fs, hp, by simpa using hparts, compact_depth_le ..⟩

/-- The two new singleton trees for a push are its fresh root and fresh gap.
Link the gap and the previously established root underneath the fresh root. -/
def pushRaw (s : Side) (t : Raw α) (g : α) : Raw α :=
  .node (orient s [.gap g, t])

def pushView (s : Side) (t : View α) (g : α) : View α :=
  match s with | .left => .branch (.gap g) t [] | .right => .branch t (.gap g) []

theorem project_push (s : Side) (t : Raw α) (g : α) (v : View α)
    (h : project t = some v) : project (pushRaw s t g) = some (pushView s v g) := by
  cases s <;> simp [pushRaw, pushView, project, orient, h, pack]

@[simp] theorem weight_push (s : Side) (t : Raw α) (g : α) :
    weight (pushRaw s t g) = weight t + 2 := by
  unfold pushRaw
  rw [weight, forestWeight_orient, forestWeight, forestWeight, forestWeight, weight]
  omega

/-- Link a tree as the first/last child of an existing root. -/
def linkRoot (s : Side) (t : Raw α) (oldChildren : List (Raw α)) : Raw α :=
  .node (orient s (t :: orient s oldChildren))

@[simp] theorem link_singleton (s : Side) (t : Raw α) :
    linkRoot s t [] = .node [t] := by simp [linkRoot]

theorem push_two_links (s : Side) (t : Raw α) (g : α) :
    pushRaw s t g = linkRoot s (.gap g) [t] := by simp [pushRaw, linkRoot]

/-- A literal parent change during order-preserving total compression. Move
the extreme grandchild to the root, immediately next to its former parent;
all off-path child lists retain their order. -/
inductive Promote (s : Side) : Raw α → Raw α → Prop where
  | step (t : Raw α) (siblings rest : List (Raw α)) :
    Promote s (.node (orient s (.node (orient s (t :: siblings)) :: rest)))
              (.node (orient s (t :: .node (orient s siblings) :: rest)))

inductive Promotes (s : Side) : Nat → Raw α → Raw α → Prop where
  | refl (t) : Promotes s 0 t t
  | snoc {k t u v} : Promotes s k t u → Promote s u v → Promotes s (k + 1) t v

def rawResiduals (s : Side) (fs : List (List (Raw α))) : List (Raw α) :=
  fs.map (fun ss => .node (orient s ss))

private theorem promote_walk (s : Side) (t : Raw α) (fs : List (List (Raw α)))
    (rest : List (Raw α)) : Promotes s fs.length
      (.node (orient s (plug s t fs :: rest)))
      (.node (orient s (t :: (rawResiduals s fs ++ rest)))) := by
  induction fs generalizing t with
  | nil => exact .refl _
  | cons ss fs ih =>
    exact .snoc (ih (.node (orient s (t :: ss)))) (.step ..)

/-- Raw state immediately after compressing the chosen gap all the way to a
fresh singleton root and immediately before deleting it. -/
def compressed (s : Side) (g : α) (fs : List (List (Raw α))) : Raw α :=
  .node (orient s (.gap g :: rawResiduals s fs))

/-- A single total compression to a fresh linked root changes exactly one
physical parent per old-to-new path edge below its old root, also for unary
vertices retaining no live subtree. -/
theorem literal_compression (s : Side) (g : α) (fs : List (List (Raw α))) :
    Promotes s fs.length (linkRoot s (plug s (.gap g) fs) []) (compressed s g fs) := by
  simpa [compressed, linkRoot] using promote_walk s (.gap g) fs []

/-- Removing an extreme child that is a literal gap, with its physical
siblings all retained. -/
inductive DeleteRootGap (s : Side) : Raw α → α → Raw α → Prop where
  | step (g : α) (rest : List (Raw α)) :
    DeleteRootGap s (.node (orient s (.gap g :: rest))) g (.node (orient s rest))

theorem delete_compressed_gap (s : Side) (g : α) (fs : List (List (Raw α))) :
    DeleteRootGap s (compressed s g fs) g (rawAfter s fs) := .step ..

/-- The precise physical operations implementing one request, with the
fresh root supplied by a link and one atomic total compression realized by
the displayed chain of parent changes. -/
structure PhysicalPop (s : Side) (t : Raw α) (g : α) (fs : List (List (Raw α))) : Prop where
  peel : Peels s t (plug s (.gap g) fs)
  compress : Promotes s fs.length (linkRoot s (plug s (.gap g) fs) []) (compressed s g fs)
  deleteGap : DeleteRootGap s (compressed s g fs) g (rawAfter s fs)

theorem Peels.physicalPop {s : Side} {t : Raw α} {g : α} {fs : List (List (Raw α))}
    (hp : Peels s t (plug s (.gap g) fs)) : PhysicalPop s t g fs :=
  ⟨hp, literal_compression .., delete_compressed_gap ..⟩

end Ghosts
