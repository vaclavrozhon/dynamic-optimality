import SplaySplit.PerturbedPacking
import SplayTraversal.MixedChildPairs

/-! Contiguous-block losses for literal perturbed source-to-root plans.
The surcharge counts physical single frames in the marked set; it does
not count the whole row once for every interval under consideration. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayTraversal.Physical

namespace Packing

def singles : Packing Nat → List Nat
  | .done => []
  | .zig f p => f.key :: p.singles
  | .double _ _ p => p.singles

def markedSingles (p : Packing Nat) (mark : Nat → Bool) : Nat :=
  (p.singles.filter mark).length

def markedExtra (p : Packing Nat) (mark : Nat → Bool) : Nat :=
  (p.extraKeys.filter mark).length

def doubleCount : Packing Nat → (Nat → Bool) → Nat
  | .done, _ => 0
  | .zig _ p, mark => p.doubleCount mark
  | .double f g p, mark => (if mark f.key && mark g.key then 1 else 0) + p.doubleCount mark

def losses : Packing Nat → List Nat
  | .done => []
  | .zig _ p => p.losses
  | .double f g p => if f.dir = g.dir then g.key :: p.losses else p.losses

theorem markedSingles_le (p : Packing Nat) (mark : Nat → Bool) :
    p.markedSingles mark ≤ p.markedExtra mark + 1 := by
  induction p with
  | done => simp [markedSingles,markedExtra,singles,extraKeys]
  | zig f p ih =>
    cases p <;> by_cases hit : mark f.key = true <;>
      simp_all [markedSingles,markedExtra,singles,extraKeys]
  | double f g p ih => simpa [markedSingles,markedExtra,singles,extraKeys] using ih

theorem markedExtra_le (p : Packing Nat) (mark : Nat → Bool) :
    p.markedExtra mark ≤ p.extra := List.length_filter_le _ _

private theorem leading_pairs (p : Packing Nat) (mark : Nat → Bool)
    (k : Nat) (post : List Bool)
    (eq : p.frames.map (fun f => mark f.key) = List.replicate k true ++ post) :
    k ≤ 2 * p.doubleCount mark + p.markedSingles mark + 1 := by
  induction p generalizing k post with
  | done =>
    have len := congrArg List.length eq
    simp [frames] at len
    omega
  | zig f p ih =>
    cases k with
    | zero => omega
    | succ k =>
      have split : mark f.key :: p.frames.map (fun f => mark f.key) =
          true :: (List.replicate k true ++ post) := by
        simpa [frames,List.replicate_succ] using eq
      obtain ⟨hit,tail⟩ := List.cons.inj split
      have price := ih k post tail
      dsimp only [markedSingles] at price
      simp [doubleCount,markedSingles,singles,hit]
      omega
  | double f g p ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        have split : mark f.key :: mark g.key :: p.frames.map (fun f => mark f.key) =
            true :: true :: (List.replicate k true ++ post) := by
          simpa [frames,List.replicate_succ] using eq
        obtain ⟨hit,tail⟩ := List.cons.inj split
        obtain ⟨hit',tail'⟩ := List.cons.inj tail
        have price := ih k post tail'
        dsimp only [markedSingles] at price
        simp [doubleCount,markedSingles,singles,hit,hit']
        omega

/-- Each block position is covered by a marked-marked double, a marked
single, or one of the two double steps crossing its endpoints. -/
theorem block_pairs (p : Packing Nat) (mark : Nat → Bool)
    (pre post : List Bool) (k : Nat)
    (eq : p.frames.map (fun f => mark f.key) = pre ++ List.replicate k true ++ post) :
    k ≤ 2 * p.doubleCount mark + p.markedSingles mark + 2 := by
  induction p generalizing pre post k with
  | done =>
    have len := congrArg List.length eq
    simp [frames] at len
    omega
  | zig f p ih =>
    cases pre with
    | nil =>
      have price := leading_pairs (.zig f p) mark k post (by simpa using eq)
      omega
    | cons a pre =>
      have tail : p.frames.map (fun f => mark f.key) =
          pre ++ List.replicate k true ++ post :=
        (List.cons.inj (by simpa [frames] using eq)).2
      have price := ih pre post k tail
      dsimp only [markedSingles] at price
      by_cases hit : mark f.key = true <;>
        simp [doubleCount,markedSingles,singles,hit] <;> omega
  | double f g p ih =>
    cases pre with
    | nil =>
      have price := leading_pairs (.double f g p) mark k post (by simpa using eq)
      omega
    | cons a pre =>
      cases pre with
      | nil =>
        cases k with
        | zero => omega
        | succ k =>
          have tail : p.frames.map (fun f => mark f.key) = List.replicate k true ++ post :=
            (List.cons.inj (List.cons.inj (by simpa [frames,List.replicate_succ] using eq)).2).2
          have price := leading_pairs p mark k post tail
          dsimp only [markedSingles] at price
          simp only [doubleCount,markedSingles,singles]
          split <;> omega
      | cons b pre =>
        have tail : p.frames.map (fun f => mark f.key) = pre ++ List.replicate k true ++ post :=
          (List.cons.inj (List.cons.inj (by simpa [frames] using eq)).2).2
        have price := ih pre post k tail
        dsimp only [markedSingles] at price
        simp only [doubleCount,markedSingles,singles]
        split <;> omega

theorem pair_marks (p : Packing Nat) (mark : Nat → Bool) (d : Dir)
    (same : ∀ f ∈ p.frames, mark f.key = true → f.dir = d) :
    p.doubleCount mark ≤ (p.losses.filter mark).length := by
  induction p with
  | done => rfl
  | zig f p ih =>
    exact ih (fun g gm => same g (by simp [frames,gm]))
  | double f g p ih =>
    have rest := ih (fun h hm => same h (by simp [frames,hm]))
    have fa := same f (by simp [frames])
    have ga := same g (by simp [frames])
    by_cases a : mark f.key = true <;> by_cases b : mark g.key = true <;>
      by_cases eq : f.dir = g.dir <;> simp_all [doubleCount,losses] <;> omega

end Packing

private theorem marked_list (xs : List Nat) (mark : Nat → Bool)
    (all : ∀ z ∈ xs, mark z = true) : xs.map mark = List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.replicate_succ,all a List.mem_cons_self,
      ih (fun z m => all z (List.mem_cons_of_mem _ m))]

/-- A literal one-sided path block pays its true double losers and the
marked extra-single frames. The constant three includes a possible
ordinary terminal zig and the two block endpoints. -/
theorem block_loss {T : BinaryTree Nat} {x : Nat} (bst : T.IsBST) (has : x ∈ T)
    (p : Packing Nat) (path : p.frames = (descend T x).2)
    (ks : List Nat) (seg : ks <:+: visited T x) (mark : Nat → Bool) (d : Dir)
    (same : ∀ f ∈ p.frames, mark f.key = true → f.dir = d) (source : mark x = false)
    (marked : ∀ z ∈ ks, mark z = true) :
    ks.length ≤ 2 * (p.losses.filter mark).length + p.markedExtra mark + 3 := by
  obtain ⟨before,after,eq⟩ := seg
  rw [visited_native bst has,←path] at eq
  have pairs := p.pair_marks mark d same
  have singles := p.markedSingles_le mark
  have tr := congrArg (fun a : List Nat => a.reverse.map mark) eq
  have rev : ks.reverse.map mark = List.replicate ks.length true := by
    rw [marked_list]
    · simp
    · intro z zm; exact marked z (List.mem_reverse.mp zm)
  have h : after.reverse.map mark ++ List.replicate ks.length true ++ before.reverse.map mark =
      false :: p.frames.map (fun f => mark f.key) := by
    simpa [SplayTraversal.Fringe.rayKeys,rev,List.map_map,Function.comp_def,source,List.append_assoc] using tr
  cases rest : after.reverse.map mark with
  | nil =>
    rw [rest] at h
    cases size : ks.length with
    | zero => omega
    | succ k => simp [size,List.replicate_succ] at h
  | cons b pre =>
    rw [rest] at h
    have price := p.block_pairs mark pre (before.reverse.map mark) ks.length
      (List.cons.inj h).2.symm
    omega

end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.markedSingles_le
#print axioms SplaySplit.Perturbed.Packing.block_pairs
#print axioms SplaySplit.Perturbed.Packing.pair_marks
#print axioms SplaySplit.Perturbed.block_loss
