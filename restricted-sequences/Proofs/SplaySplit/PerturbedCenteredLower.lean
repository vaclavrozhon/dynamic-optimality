import SplaySplit.PerturbedExteriorCubic

/-! A fixed lower half around a surviving center needs at most two
phases: exterior before its first source, and one proper arm afterwards. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Packet (palette)
open SplaySplit.Perturbed.Packet (physicalConstant)
noncomputable section
attribute [local instance] Classical.propDecidable

def centerConstant : Nat := max 16 physicalConstant

private theorem enlarge {t C D g G q Q V W : Nat} (coefficient : C ≤ D)
    (labels : g ≤ G) (rows : q ≤ Q) (volume : V ≤ W) :
    C * (t^4 * (g + 1) + t^2 * (q + 1) + V) ≤
      D * (t^4 * (G + 1) + t^2 * (Q + 1) + W) := by
  apply Nat.mul_le_mul coefficient
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right labels 1))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right rows 1))) volume

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

theorem during_full : during (0 : Fin (n + 1)) (Fin.last n) = univ := by
  ext i
  simp [during]

theorem sum_cut (s : Fin (n + 1)) (work : Fin n → Nat) :
    (∑ i, work i) = (∑ i ∈ during 0 s, work i) + ∑ i ∈ during s (Fin.last n), work i := by
  have dis : Disjoint (during 0 s) (during s (Fin.last n)) := by
    apply disjoint_left.2
    intro i first second
    exact (during_mem.1 first).2.not_ge (during_mem.1 second).1
  have cover : during 0 s ∪ during s (Fin.last n) = univ := by
    ext i
    simp only [mem_univ, mem_union, during_mem, Fin.val_zero, Fin.val_last]
    apply iff_true_intro
    rcases lt_or_ge i.val s.val with before | after
    · exact .inl ⟨Nat.zero_le _, before⟩
    · exact .inr ⟨after, i.isLt⟩
  rw [←sum_union dis, cover]

theorem lower_center_cubic {base center : Nat} (bounds : base ≤ center)
    (last : center ∈ H.tree (Fin.last n)) (f : Nat → Nat) (mono : Monotone f)
    (single : ∀ i, base ≤ H.query i → H.query i ≤ center →
      ∀ y ∈ (clip base center (H.tree 0)).inorder, f y = f (H.query i) → y = H.query i)
    (t : Nat) (positive : 1 ≤ t) :
    t * (∑ i, (colors f (H.rowHits i base center)).card) ≤
      2 * centerConstant * (t^4 * ((palette (clip base center (H.tree 0)) f).card + 1) +
        t^2 * ((∑ i, H.positive i base center) + (∑ i, H.singleFee i base center) + 1) +
          ∑ i, (H.rowHits i base center).length) := by
  let G := (palette (clip base center (H.tree 0)) f).card
  let Q := (∑ i, H.positive i base center) + (∑ i, H.singleFee i base center)
  let V := ∑ i, (H.rowHits i base center).length
  let budget := t^4 * (G + 1) + t^2 * (Q + 1) + V
  have alive (s : Fin (n + 1)) : center ∈ H.tree s :=
    H.keys_antitone center (Fin.le_last s) last
  let own := univ.filter (fun i : Fin n => base ≤ H.query i ∧ H.query i < center)
  have outside (i : Fin n) (none : i ∉ own) : H.query i < base ∨ center < H.query i := by
    have missing : ¬(base ≤ H.query i ∧ H.query i < center) := by simpa [own] using none
    have ne := H.center_not_queried last i
    omega
  have kept (i : Fin n) (out : H.query i < base ∨ center < H.query i) : H.KeepsBand i base center :=
    H.keepsBand_of_survivor i out (alive i.succ) bounds le_rfl
  have virgin (a b : Fin (n + 1)) (ab : a ≤ b)
      (out : ∀ i ∈ during a b, H.query i < base ∨ center < H.query i) :
      t * (∑ i ∈ during a b, (colors f (H.rowHits i base center)).card) ≤ centerConstant * budget := by
    have raw := H.exterior_cubic bounds a b ab out (fun i im => kept i (out i im)) f mono t positive
    have palette := card_le_card (H.palette_restrict (Fin.zero_le a) (le_refl base) (le_refl center) f)
    have rows : (∑ i ∈ during a b, H.positive i base center) +
        (∑ i ∈ during a b, H.singleFee i base center) ≤ Q :=
      Nat.add_le_add (sum_le_sum_of_subset (subset_univ _))
        (sum_le_sum_of_subset (subset_univ _))
    have volume : (∑ i ∈ during a b, (H.rowHits i base center).length) ≤ V :=
      sum_le_sum_of_subset (subset_univ _)
    exact raw.trans (enlarge (le_max_left 16 physicalConstant) palette rows volume)
  by_cases non : own.Nonempty
  · let s := own.min' non
    have sm : s ∈ own := own.min'_mem non
    obtain ⟨entry, low⟩ : base ≤ H.query s ∧ H.query s < center := (mem_filter.1 sm).2
    have first : ∀ i ∈ during 0 s.castSucc, H.query i < base ∨ center < H.query i := by
      intro i im
      apply outside i
      intro old
      exact (during_mem.1 im).2.not_ge (own.min'_le i old)
    have left := virgin 0 s.castSucc (Fin.zero_le _) first
    have P := H.lower_proper bounds last s entry low
    have eligible : ∀ i ∈ during s.castSucc (Fin.last n),
        H.lowerCut base center i.castSucc ≤ H.query i → H.query i ≤ center →
        ∀ y ∈ (clip (H.lowerCut base center s.castSucc) center (H.tree s.castSucc)).inorder,
          f y = f (H.query i) → y = H.query i := by
      intro i _ lower upper y ym same
      exact single i ((H.lowerCut_base base center i.castSucc).trans lower) upper y
        (H.clip_key_back (Fin.zero_le _) (H.lowerCut_base base center s.castSucc) le_rfl ym) same
    have right := P.cubic f mono eligible t positive
    have hits (i : Fin n) := H.fixed_lower_hits (base := base) i (alive i.castSucc)
    have positives (i : Fin n) : H.positive i (H.lowerCut base center i.castSucc) center =
        H.positive i base center := by simp only [BranchTrace.positive, hits]
    have fees (i : Fin n) := H.fixed_lower_fee (base := base) i (alive i.castSucc)
    simp only [hits, positives, fees] at right
    have palette := card_le_card (H.palette_restrict (Fin.zero_le s.castSucc)
      (H.lowerCut_base base center s.castSucc) (le_refl center) f)
    have rows : (∑ i ∈ during s.castSucc (Fin.last n), H.positive i base center) +
        (∑ i ∈ during s.castSucc (Fin.last n), H.singleFee i base center) ≤ Q :=
      Nat.add_le_add (sum_le_sum_of_subset (subset_univ _))
        (sum_le_sum_of_subset (subset_univ _))
    have volume : (∑ i ∈ during s.castSucc (Fin.last n), (H.rowHits i base center).length) ≤ V :=
      sum_le_sum_of_subset (subset_univ _)
    have rightPrice := right.trans (enlarge (le_max_right 16 physicalConstant) palette rows volume)
    change _ ≤ centerConstant * budget at rightPrice
    rw [sum_cut s.castSucc (fun i => (colors f (H.rowHits i base center)).card), Nat.mul_add]
    change _ ≤ 2 * centerConstant * budget
    rw [Nat.mul_assoc]
    omega
  · have all : ∀ i ∈ during 0 (Fin.last n), H.query i < base ∨ center < H.query i := by
      intro i _
      exact outside i (fun yes => non ⟨i, yes⟩)
    have raw := virgin 0 (Fin.last n) (Fin.zero_le _) all
    rw [during_full] at raw
    change _ ≤ 2 * centerConstant * budget
    rw [Nat.mul_assoc]
    omega

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.lower_center_cubic
