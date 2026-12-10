import SplaySplit.PerturbedReflectionMeters

/-! The actual extra-key pool is preserved by rank reflection. The
cardinality equality is per physical row and per reflected rank band. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath

namespace Packing
theorem extraKeys_frames (p : Packing Nat) :
    ∀ y ∈ p.extraKeys, y ∈ p.frames.map Frame.key := by
  induction p with
  | done => simp [extraKeys]
  | zig f p ih =>
    cases p <;> simp_all [extraKeys,frames]
  | double f g p ih =>
    intro y ym
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih y ym))
end Packing

noncomputable section
namespace BranchTrace
variable {n N : Nat} (H : BranchTrace n)

theorem extra_key_bound (bound : ∀ y ∈ H.tree 0, y ≤ N) (i : Fin n)
    {y : Nat} (ym : y ∈ (H.packing i).extraKeys) : y ≤ N := by
  have frame := (H.packing i).extraKeys_frames y ym
  rw [H.path] at frame
  have seen : y ∈ visited (H.tree i.castSucc) (H.query i) := by
    rw [visited_native (H.bst i.castSucc) (H.present i)]
    exact List.mem_append_left _ (List.mem_reverse.mpr frame)
  exact H.bounded bound i.castSucc y (visited_mem seen)

theorem mirror_singleFee (bound : ∀ y ∈ H.tree 0, y ≤ N)
    {lo hi : Nat} (ln : lo ≤ N) (hn : hi ≤ N) (i : Fin n) :
    (H.mirrored bound).singleFee i (N-hi) (N-lo) = H.singleFee i lo hi := by
  let rows := (H.mirrored bound).rowHits i (N-hi) (N-lo)
  let old := H.rowHits i lo hi
  have names : rows.map (N-·) = old := H.mirror_row_names bound ln hn i
  have mirrorBound {y : Nat} (ym : y ∈ rows) : y ≤ N := by
    obtain ⟨_,range⟩ := List.mem_filter.mp ym
    have upper : y ≤ N-lo := (of_decide_eq_true range).2
    omega
  have originalBound {y : Nat} (ym : y ∈ old) : y ≤ N :=
    H.bounded bound i.castSucc y (visited_mem (List.mem_filter.mp ym).1)
  have extras : ((H.mirrored bound).packing i).extraKeys =
      (H.packing i).extraKeys.map (N-·) := (H.packing i).mirrored_extraKeys N
  unfold singleFee
  apply Finset.card_bij (fun y _ => N-y)
  · intro y ym
    obtain ⟨seen,extra⟩ := mem_inter.mp ym
    have visit : N-y ∈ old := by
      rw [←names]
      exact List.mem_map_of_mem (List.mem_toFinset.mp seen)
    have paid : N-y ∈ (H.packing i).extraKeys := by
      have member := List.mem_toFinset.mp extra
      rw [extras] at member
      obtain ⟨z,zm,eq⟩ := List.mem_map.mp member
      have zn := H.extra_key_bound bound i zm
      have back : N-y = z := by omega
      exact back.symm ▸ zm
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr visit,List.mem_toFinset.mpr paid⟩
  · intro y ym z zm eq
    have yn := mirrorBound (List.mem_toFinset.mp (mem_inter.mp ym).1)
    have zn := mirrorBound (List.mem_toFinset.mp (mem_inter.mp zm).1)
    omega
  · intro z zm
    obtain ⟨seen,extra⟩ := mem_inter.mp zm
    have visit : z ∈ old := List.mem_toFinset.mp seen
    have zn := originalBound visit
    have mirroredVisit : N-z ∈ rows := by
      have mapped : z ∈ rows.map (N-·) := names.symm ▸ visit
      obtain ⟨y,ym,eq⟩ := List.mem_map.mp mapped
      have yn := mirrorBound ym
      have back : N-z = y := by omega
      exact back.symm ▸ ym
    have mirroredExtra : N-z ∈ ((H.mirrored bound).packing i).extraKeys := by
      rw [extras]
      exact List.mem_map_of_mem (List.mem_toFinset.mp extra)
    exact ⟨N-z,mem_inter.mpr ⟨List.mem_toFinset.mpr mirroredVisit,
      List.mem_toFinset.mpr mirroredExtra⟩,Nat.sub_sub_self zn⟩

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.Packing.extraKeys_frames
#print axioms SplaySplit.Perturbed.BranchTrace.mirror_singleFee
