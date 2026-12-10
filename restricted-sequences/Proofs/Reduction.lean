import Heights.Cartesian
import Ghosts.Accounting

/-! A height-tree update and a physical extreme compression have the same
unlabelled gap shape. Gap labels can be forgotten because the in-order gap
position identifies every separator in the live height list. -/

namespace DequeReduction

open DequeHeights
open Ghosts

mutual
  def shape : Tree → View Unit
    | .gap => .gap ()
    | .branch _ a b cs => .branch (shape a) (shape b) (shapes cs)
  def shapes : Children → List (View Unit)
    | .nil => []
    | .cons t ts => shape t :: shapes ts
end

@[simp] theorem shapes_toList : ∀ cs : Children, shapes cs = cs.toList.map shape
  | .nil => rfl
  | .cons t cs => by simp [shapes, Children.toList, shapes_toList cs]

theorem pack_shape_join (h : Int) (ts : List Tree) (hn : ts ≠ []) :
    pack (ts.map shape) = some (shape (join h ts)) := by
  cases ts with
  | nil => contradiction
  | cons a ts =>
    cases ts with
    | nil => rfl
    | cons b bs => simp [pack, shape, join]

def turn : Side → Tree → Tree
  | .left, t => t
  | .right, t => mirror t

@[simp] theorem turn_twice (s : Side) (t : Tree) : turn s (turn s t) = t := by
  cases s <;> simp [turn]

def seen (s : Side) (t : Tree) := shape (turn s t)

theorem packed_seen_join (s : Side) (h : Int) (ts : List Tree) (hn : ts ≠ []) :
    pack (orient s (ts.map (seen s))) = some (seen s (join h ts)) := by
  cases s with
  | left => exact pack_shape_join h ts hn
  | right =>
    have hx := pack_shape_join h ((ts.map mirror).reverse) (by simpa using hn)
    change pack (ts.map (fun t => shape (mirror t))).reverse = some (shape (mirror (join h ts)))
    simpa [mirror_join, List.map_reverse, Function.comp_def] using hx

theorem parts_seen (s : Side) : ∀ t : Tree,
    Parts s (seen s t) () ((parts t).map (seen s))
  | .gap => by cases s <;> exact .gap ()
  | .branch h a b cs => by
    have hu : join h (a :: b :: cs.toList) = .branch h a b cs := by simp [join]
    have hr : join h (b :: cs.toList) = residual h b cs := by cases cs <;> simp [join, Children.toList, residual]
    have ho := packed_seen_join s h (a :: b :: cs.toList) (by simp)
    have hs := packed_seen_join s h (b :: cs.toList) (by simp)
    rw [hu] at ho
    rw [hr] at hs
    simpa only [parts, List.map_append, List.map_singleton] using
      (Parts.branch (seen s b) (cs.toList.map (seen s)) (parts_seen s a) ho hs)

end DequeReduction

namespace DequeReduction

open DequeHeights Ghosts

def popAt (s : Side) (h : Int) (t : Tree) : Tree :=
  turn s (pop h (turn s t))

def depthAt (s : Side) (t : Tree) : Nat := (parts (turn s t)).length

/-- Nonempty dictionaries have at least one genuine branch on either
extreme path, even when the deletion leaves only one gap. -/
theorem nonempty_parts (t : Tree) (hn : keys t ≠ []) : parts t ≠ [] := by
  cases t with
  | gap => exact False.elim (hn rfl)
  | branch h a b cs => simp [parts]

theorem turned_nonempty_parts (t : Tree) (s : Side) (hn : keys t ≠ []) :
    parts (turn s t) ≠ [] := by
  apply nonempty_parts
  cases s with
  | left => exact hn
  | right => simpa [turn, mirror_keys] using hn

/-- One literal extreme leaf compression simultaneously simulates the
correct state and pays for the entire height-record path. -/
theorem simulate_pop (s : Side) (h : Int) (t : Tree) (raw : Raw Unit)
    (ht : project raw = some (shape t)) (hn : keys t ≠ []) :
    ∃ fs, PhysicalPop s raw () fs ∧
      project (rawAfter s fs) = some (shape (popAt s h t)) ∧ depthAt s t ≤ fs.length := by
  obtain ⟨g, fs, hpeel, hpart, hlen⟩ := project_pop_parts_any s raw _ ht
  cases g
  have hmodel := parts_seen s (turn s t)
  have hbase : seen s (turn s t) = shape t := by simp [seen]
  rw [hbase] at hmodel
  have hsame := (hpart.functional hmodel).2
  have hx := packed_seen_join s h (parts (turn s t)) (turned_nonempty_parts t s hn)
  refine ⟨fs, hpeel.physicalPop, ?_, ?_⟩
  · rw [project_rawAfter, hsame]
    exact hx
  · simpa [depthAt, hsame] using hlen

def LegalOp (op : Operation) (xs : List Int) : Prop :=
  match op with
  | .pushL | .pushR => True
  | .popL | .popR => xs ≠ []

def Legal (xs : List Int) : Program → Prop
  | [] => True
  | (h, op) :: rest => LegalOp op xs ∧ Legal (heightStep h op xs) rest

end DequeReduction

namespace DequeReduction

open DequeHeights Ghosts

/-- The counters of a complete legal physical replay bound all record
touches. Neither validity of the arbitrary initial profile nor legality of
future parent changes is a hypothesis of the compression-cost theorem. -/
theorem trace_from (p : Program) (t : Tree) (raw : Raw Unit)
    (ht : project raw = some (shape t))
    (valid : Valid t) (fresh : Fresh (keys t) p) (legal : Legal (keys t) p) :
    ∃ u b, RawRun raw u b ∧ project u = some (shape (treeRun t p)) ∧
      treeRunCost t p ≤ b.pushes + b.parentChanges ∧ b.pushes + b.pops = p.length := by
  induction p generalizing t raw with
  | nil => exact ⟨raw, .empty, .done raw, ht, Nat.le_refl _, rfl⟩
  | cons row rest ih =>
    obtain ⟨h, op⟩ := row
    obtain ⟨f, fs⟩ := fresh
    obtain ⟨allow, ls⟩ := legal
    let nt := treeStep h op t
    have nv : Valid nt := valid_step op valid f
    have nk : keys nt = heightStep h op (keys t) := step_keys h op t valid
    have nf : Fresh (keys nt) rest := nk.symm ▸ fs
    have nl : Legal (keys nt) rest := nk.symm ▸ ls
    have tail := fun (r : Raw Unit) (hr : project r = some (shape nt)) => ih nt r hr nv nf nl
    cases op with
    | pushL =>
      have hp := project_push .left raw () (shape t) ht
      obtain ⟨u,b,hr,hu,hk,hn⟩ := tail _ hp
      dsimp only [nt] at hk
      refine ⟨u, b.push, .push .left () hr, hu, ?_, ?_⟩
      · simp only [treeRunCost,treeCost,Bill.push]; omega
      · simp only [Bill.push,List.length_cons]; omega
    | pushR =>
      have hp := project_push .right raw () (shape t) ht
      obtain ⟨u,b,hr,hu,hk,hn⟩ := tail _ hp
      dsimp only [nt] at hk
      refine ⟨u, b.push, .push .right () hr, hu, ?_, ?_⟩
      · simp only [treeRunCost,treeCost,Bill.push]; omega
      · simp only [Bill.push,List.length_cons]; omega
    | popL =>
      obtain ⟨path,hp,hs,hdepth⟩ := simulate_pop .left h t raw ht allow
      obtain ⟨u,b,hr,hu,hk,hn⟩ := tail _ hs
      dsimp only [nt] at hk
      refine ⟨u, _, .pop hp hr, hu, ?_, ?_⟩
      · simp only [treeRunCost,treeCost,Bill.pop]
        change (parts t).length ≤ path.length at hdepth
        omega
      · simp only [Bill.pop,List.length_cons]; omega
    | popR =>
      obtain ⟨path,hp,hs,hdepth⟩ := simulate_pop .right h t raw ht allow
      obtain ⟨u,b,hr,hu,hk,hn⟩ := tail _ hs
      dsimp only [nt] at hk
      refine ⟨u, _, .pop hp hr, hu, ?_, ?_⟩
      · simp only [treeRunCost,treeCost,Bill.pop]
        change (parts (mirror t)).length ≤ path.length at hdepth
        omega
      · simp only [Bill.pop,List.length_cons]; omega

end DequeReduction

namespace DequeReduction

open DequeHeights Ghosts

mutual
  theorem initial_weight : ∀ t : Tree, weight (embed (shape t)) = nodes t
    | .gap => rfl
    | .branch h a b cs => by
      rw [shape, embed, weight, forestWeight, forestWeight, initial_weight a, initial_weight b,
          initial_forest_weight cs, nodes]
      omega
  theorem initial_forest_weight : ∀ cs : Children,
      forestWeight (embedList (shapes cs)) = childNodes cs
    | .nil => rfl
    | .cons a cs => by
      rw [shapes, embedList, forestWeight, initial_weight a, initial_forest_weight cs, childNodes]
end

/-- The original mathematical work delegated to the external compression
bound is isolated here as an explicit theorem hypothesis. The unit on each
physical gap is a dummy label; occurrences are separate vertices. -/
def CompressionBound (k : Nat) : Prop :=
  ∀ (u v : Raw Unit) (b : Bill), RawRun u v b →
    b.parentChanges ≤ k * (weight u + b.allocations + b.pops)

theorem linear_of_compressions (k : Nat) (bound : CompressionBound k)
    (xs : List Int) (p : Program) (fresh : Fresh xs p) (legal : Legal xs p) :
    heightRunCost xs p ≤ p.length + k * (2 * xs.length + 1 + 2 * p.length) := by
  let t := build xs
  have hk : keys t = xs := keys_build xs
  obtain ⟨v,b,hr,_,hc,hn⟩ :=
    trace_from p t (embed (shape t)) (project_embed _) (valid_build xs)
      (hk.symm ▸ fresh) (hk.symm ▸ legal)
  have hp := bound _ _ _ hr
  rw [initial_weight] at hp
  have hi : nodes t ≤ 2 * xs.length + 1 := initial_nodes xs
  have total : nodes t + b.allocations + b.pops ≤ 2 * xs.length + 1 + 2 * p.length := by
    unfold Bill.allocations
    omega
  have hm := Nat.le_trans hp (Nat.mul_le_mul_left k total)
  rw [canonical_cost_run xs p fresh]
  change treeRunCost t p ≤ _
  omega

end DequeReduction
