import SplaySplit.PerturbedOwnSingles
import SplaySplit.PerturbedBranch

/-! Exact order reflection of the modified rotation plans and their actual
destructive branches. Single positions, budget and role labels are kept. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath

namespace Packing

def mirrored (N : Nat) : Packing Nat → Packing Nat
  | .done => .done
  | .zig f p => .zig (invFrame N f) (p.mirrored N)
  | .double f g p => .double (invFrame N f) (invFrame N g) (p.mirrored N)

theorem mirrored_frames (N : Nat) (p : Packing Nat) :
    (p.mirrored N).frames = p.frames.map (invFrame N) := by
  induction p <;> simp_all [mirrored,frames]

theorem mirrored_run (N : Nat) (p : Packing Nat) (T : BinaryTree Nat) :
    (p.mirrored N).run (invT N T) = invT N (p.run T) := by
  induction p generalizing T with
  | done => rfl
  | zig f p ih =>
    simpa only [mirrored,run,inv_splayUp,List.map_cons,List.map_nil] using ih (splayUp T [f])
  | double f g p ih =>
    simpa only [mirrored,run,inv_splayUp,List.map_cons,List.map_nil] using ih (splayUp T [f,g])

theorem mirrored_extraKeys (N : Nat) (p : Packing Nat) :
    (p.mirrored N).extraKeys = p.extraKeys.map (N-·) := by
  induction p with
  | done => rfl
  | zig f p ih => cases p <;> simp_all [mirrored,extraKeys,invFrame]
  | double f g p ih => simpa [mirrored,extraKeys] using ih

theorem mirrored_extra (N : Nat) (p : Packing Nat) : (p.mirrored N).extra = p.extra := by
  simp [extra,p.mirrored_extraKeys N]

theorem mirrored_finish {N x : Nat} {T : BinaryTree Nat} (p : Packing Nat)
    (xn : x ≤ N) (bound : ∀ k ∈ T, k ≤ N) :
    (p.mirrored N).finish (invT N T) (N-x) = invT N (p.finish T x) := by
  simp only [finish,inv_descend xn bound,mirrored_run]

theorem mirrored_tape {N lo hi : Nat} (p : Packing Nat) (ln : lo ≤ N) (hn : hi ≤ N)
    (bound : ∀ f ∈ p.frames, f.key ≤ N) :
    ((p.mirrored N).tape (N-hi) (N-lo)).map (renameRole (N-·)) = p.tape lo hi := by
  induction p with
  | done => rfl
  | zig f p ih =>
    have next := ih (fun g gm => bound g (by simp [frames,gm]))
    simp [mirrored,tape,tagged_map,next,invFrame,inv_select (bound f (by simp [frames])) ln hn]
  | double f g p ih =>
    have next := ih (fun j jm => bound j (by simp [frames,jm]))
    simp [mirrored,tape,tagged_map,next,invFrame,inv_select (bound f (by simp [frames])) ln hn,
      inv_select (bound g (by simp [frames])) ln hn]

theorem finish_bounded {N x : Nat} {T : BinaryTree Nat} (p : Packing Nat)
    (path : p.frames = (descend T x).2) (bound : ∀ k ∈ T, k ≤ N) :
    ∀ k ∈ p.finish T x, k ≤ N := fun k km => bound k ((p.finish_member path).1 km)

end Packing

namespace BranchTrace
variable {n N : Nat} (H : BranchTrace n)

theorem bounded (bound : ∀ y ∈ H.tree 0, y ≤ N) (s : Fin (n+1)) :
    ∀ y ∈ H.tree s, y ≤ N := fun y ym => bound y (H.keys_antitone y (Fin.zero_le s) ym)

def mirrored (bound : ∀ y ∈ H.tree 0, y ≤ N) : BranchTrace n where
  tree := fun s => invT N (H.tree s)
  query := fun i => N-H.query i
  packing := fun i => (H.packing i).mirrored N
  initial_bst := inv_bst H.initial_bst bound
  present := by
    intro i
    rw [mem_iff_mem_toKeyList,inv_keys]
    exact List.mem_map.2 ⟨H.query i,List.mem_reverse.2 (mem_iff_mem_toKeyList.1 (H.present i)),rfl⟩
  path := by
    intro i
    rw [(H.packing i).mirrored_frames,
      inv_descend (H.bounded bound i.castSucc _ (H.present i)) (H.bounded bound i.castSucc)]
    simp only [H.path]
  split := by
    intro i
    obtain ⟨l,r,result,next⟩ := H.split i
    refine ⟨invT N r,invT N l,?_,?_⟩
    · rw [(H.packing i).mirrored_finish (H.bounded bound i.castSucc _ (H.present i))
        (H.bounded bound i.castSucc),result]
      rfl
    · rcases next with left | right
      · exact .inr (congrArg (invT N) left)
      · exact .inl (congrArg (invT N) right)

end BranchTrace
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.mirrored_run
#print axioms SplaySplit.Perturbed.Packing.mirrored_extra
#print axioms SplaySplit.Perturbed.Packing.mirrored_finish
#print axioms SplaySplit.Perturbed.Packing.mirrored_tape
#print axioms SplaySplit.Perturbed.BranchTrace.mirrored
