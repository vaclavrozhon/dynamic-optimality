import Ghosts.Projection

/-! Physical resource counts for the raw simulation. Only the linear bound for
the total length of legal deque-ordered compressions is external. -/

namespace Ghosts

theorem Peels.weight_le {s : Side} {t u : Raw α} (h : Peels s t u) :
    weight u ≤ weight t := by
  induction h with
  | refl => exact Nat.le_refl _
  | cons hp _ ih => have := hp.weight s; omega

/-- Count the number of actual end-leaf removals, without allowing any other
changes in a cleanup. -/
inductive CountPeels (s : Side) : Nat → Raw α → Raw α → Prop where
  | refl (t) : CountPeels s 0 t t
  | cons {t u v k} : Peel s t u → CountPeels s k u v → CountPeels s (k + 1) t v

theorem Peels.counted {s : Side} {t u : Raw α} (h : Peels s t u) :
    CountPeels s (weight t - weight u) t u := by
  induction h with
  | refl => simp [CountPeels.refl]
  | @cons t mid u hp ps ih =>
    have hw := hp.weight s
    have hw' := ps.weight_le
    have eq : weight t - weight u = (weight mid - weight u) + 1 := by omega
    rw [eq]
    exact .cons hp ih

private def frameWeight (ss : List (Raw α)) := 1 + forestWeight ss

private theorem weight_plug_formula (s : Side) (t : Raw α) (fs : List (List (Raw α))) :
    weight (plug s t fs) = weight t + (fs.map frameWeight).sum := by
  induction fs generalizing t with
  | nil => simp [plug]
  | cons ss fs ih =>
    rw [plug, ih, weight, forestWeight_orient, forestWeight]
    simp [frameWeight]
    omega

private theorem weight_resid (s : Side) (ss : List (Raw α)) :
    weight (.node (orient s ss)) = frameWeight ss := by rw [weight, forestWeight_orient]; rfl

/-- After exposure, a pop allocates one fresh root and deletes one live gap,
leaving the same physical node count. -/
theorem weight_rawAfter (s : Side) (g : α) (fs : List (List (Raw α))) :
    weight (rawAfter s fs) = weight (plug s (.gap g) fs) := by
  rw [weight_plug_formula, rawAfter, weight, weight, forestWeight_orient, forestWeight_eq]
  simp only [List.map_map, Function.comp_def, weight_resid]

/-- Four resource counters. A pop incurs the actual number of physical
parent changes, independently of the depth of its compact projected path. -/
structure Bill where
  pushes : Nat
  pops : Nat
  ghostDeletions : Nat
  parentChanges : Nat
  deriving DecidableEq, Repr

def Bill.empty : Bill := ⟨0,0,0,0⟩
def Bill.push (b : Bill) : Bill := { b with pushes := b.pushes + 1 }
def Bill.pop (b : Bill) (ghosts changes : Nat) : Bill :=
  ⟨b.pushes, b.pops + 1, b.ghostDeletions + ghosts, b.parentChanges + changes⟩

/-- Abstract allocated physical singleton vertices beyond the initial raw tree.
A push allocates two, a pop allocates one. -/
def Bill.allocations (b : Bill) := 2*b.pushes + b.pops

/-- A legal execution of arbitrary mixed requests. Its constructors prepend
one update, which is convenient for induction on an input operation list. -/
inductive RawRun : Raw α → Raw α → Bill → Prop where
  | done (t) : RawRun t t .empty
  | push {t u b} (s : Side) (g : α) (rest : RawRun (pushRaw s t g) u b) :
    RawRun t u b.push
  | pop {t u b s g fs} (step : PhysicalPop s t g fs) (rest : RawRun (rawAfter s fs) u b) :
    RawRun t u (b.pop (weight t - weight (plug s (.gap g) fs)) fs.length)

/-- Global accounting. Every ghost deleted during the run was present
initially or was released by an operation that allocated physical vertices. -/
theorem RawRun.balance {t u : Raw α} {b : Bill} (run : RawRun t u b) :
    weight u + b.ghostDeletions = weight t + 2*b.pushes := by
  induction run with
  | done => simp [Bill.empty]
  | push s g _ ih => simp [Bill.push] at *; omega
  | @pop t u b s g fs step _ ih =>
    have hw := step.peel.weight_le
    have hp := weight_rawAfter s g fs
    simp [Bill.pop] at *
    omega

theorem RawRun.ghost_bound {t u : Raw α} {b : Bill} (run : RawRun t u b) :
    b.ghostDeletions ≤ weight t + 2*b.pushes := by have := run.balance; omega

mutual
  /-- Initial compact tree seen as a fully physical ordered tree containing
  one vertex for each genuine branch and live gap. -/
  def embed : View α → Raw α
    | .gap g => .gap g
    | .branch a b ts => .node (embed a :: embed b :: embedList ts)
  def embedList : List (View α) → List (Raw α)
    | [] => []
    | t :: ts => embed t :: embedList ts
end

mutual
  theorem project_embed (t : View α) : project (embed t) = some t := by
    cases t with
    | gap => rfl
    | branch a b ts =>
      rw [embed, project, projectForest, projectForest, project_embed a, project_embed b,
          project_embedList ts]
      rfl
  theorem project_embedList (ts : List (View α)) : projectForest (embedList ts) = ts := by
    cases ts with
    | nil => rfl
    | cons t ts => rw [embedList, projectForest, project_embed t, project_embedList ts]; rfl
end

mutual
  def gaps : View α → Nat
    | .gap _ => 1
    | .branch a b ts => gaps a + gaps b + forestGaps ts
  def forestGaps : List (View α) → Nat
    | [] => 0
    | t :: ts => gaps t + forestGaps ts
end

mutual
  /-- No initial representation needs more than twice the number of gap
  leaves minus one physical vertices. -/
  theorem weight_embed_le (t : View α) : weight (embed t) + 1 ≤ 2 * gaps t := by
    cases t with
    | gap => exact Nat.le_refl 2
    | branch a b ts =>
      have ha := weight_embed_le a
      have hb := weight_embed_le b
      have ht := forestWeight_embed_le ts
      rw [embed, weight, forestWeight, forestWeight, gaps]
      omega
  theorem forestWeight_embed_le (ts : List (View α)) :
      forestWeight (embedList ts) + ts.length ≤ 2 * forestGaps ts := by
    cases ts with
    | nil => exact Nat.le_refl 0
    | cons t ts =>
      have ht := weight_embed_le t
      have hs := forestWeight_embed_le ts
      rw [embedList, forestWeight, List.length_cons, forestGaps]
      omega
end

end Ghosts
