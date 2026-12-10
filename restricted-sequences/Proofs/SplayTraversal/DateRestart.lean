import SplayTraversal.DateFour

/-! A phase of an existing Splay history can restart with a charge only
for distinct, actually touched vertices that begin the phase nonfirm. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary SplayPath Finset
noncomputable section
attribute [local instance] Classical.propDecidable

theorem focus_eq {T : BinaryTree Nat} {y : Nat} {l r : BinaryTree Nat}
    (bst : T.IsBST) (sub : WholeSubtree (node y l r) T) : (descend T y).1=node y l r := by
  induction T with
  | nil => cases sub
  | node k a b ia ib =>
    cases sub with
    | root => simp [descend_node_eq]
    | left old =>
      have low:=lt_of_IsBST_left _ _ _ bst (old.key_mem (.here : y∈node y l r))
      simpa [descend_node_lt low] using ia (IsBST_left_of_IsBST bst) old
    | right old =>
      have high:=gt_of_IsBST_right _ _ _ bst (old.key_mem (.here : y∈node y l r))
      simpa [descend_node_gt high] using ib (IsBST_right_of_IsBST bst) old

theorem firm_off_path {h T v x y} (bst : T.IsBST) (has : x∈T) (miss : y∉visited T x) :
    Firm (paint h v T x) (splay T x) y ↔ Firm h T y := by
  refine ⟨?_,fun old=>firm_survives bst has old miss⟩
  intro final
  obtain ⟨a,b,whereY⟩:=exists_original_branch (next_member.1 (firm_present final))
  have outside : x∉(node y a b : BinaryTree Nat):=fun xm=>miss ((hit_root_iff bst has whereY).2 xm)
  have kept:=ordinary_frozen bst has whereY outside
  obtain ⟨l,r,new,coldL,coldR⟩:=final
  have eq:= (focus_eq (IsBST_splay T x bst) kept).symm.trans (focus_eq (IsBST_splay T x bst) new)
  obtain ⟨_,rfl,rfl⟩:=BinaryTree.node.inj eq
  have untouched (z) (zm : z∈(node y a b : BinaryTree Nat)) : paint h v T x z=h z:=by
    simp [paint,missed_keys bst has whereY outside zm]
  rw [untouched y .here] at coldL coldR
  exact ⟨a,b,whereY,cold_congr (fun z m=>untouched z (.left m)) coldL,
    cold_congr (fun z m=>untouched z (.right m)) coldR⟩

def phaseKeys (T : BinaryTree Nat) : List Nat → Finset Nat
  | [] => ∅
  | x::xs => (visited T x).toFinset ∪ phaseKeys (splay T x) xs

theorem phase_firm_iff {T : BinaryTree Nat} {h : Height} {t y : Nat} (w : List Nat)
    (bst : T.IsBST) (has : ∀x∈w,x∈T) (skip : y∉phaseKeys T w) :
    Firm (runFrom t T h w).2 (runFrom t T h w).1 y ↔ Firm h T y := by
  induction w generalizing t T h with
  | nil => rfl
  | cons x xs ih =>
    have row : y∉visited T x := fun m=>skip (mem_union_left _ (List.mem_toFinset.2 m))
    have tail : y∉phaseKeys (splay T x) xs := fun m=>skip (mem_union_right _ m)
    exact (ih (t:=t+1) (h:=paint h (t:Int) T x) (IsBST_splay T x bst)
      (fun z m=>next_member.2 (has z (.tail _ m))) tail).trans (firm_off_path bst (has _ (.head _)) row)

/-- At a real phase boundary firm vertices elsewhere in the dictionary
cannot subsidize the measured phase. The charge here is confined to the
actually exposed, initially nonfirm portion. -/
theorem sparse_phase_bill_four {T : BinaryTree Nat} {h : Height} {t : Nat} (w : List Nat)
    (bst : T.IsBST) (valid : Valid h T) (fresh : Cold h (t:Int) T) (has : ∀x∈w,x∈T) :
    RotationCost T w ≤ 4*recordsFrom t T h w + 2*((phaseKeys T w) \ (firmKeys h T)).card := by
  let final:=runFrom t T h w
  let A:=firmKeys h T
  let B:=firmKeys final.2 final.1
  let U:=phaseKeys T w
  have diff : B \ A ⊆ U \ A := by
    intro y m
    obtain ⟨new,absent⟩:=mem_sdiff.1 m
    refine mem_sdiff.2 ⟨?_,absent⟩
    by_contra skipped
    exact absent (mem_firmKeys.2 ((phase_firm_iff (t:=t) w bst has skipped).1 (mem_firmKeys.1 new)))
  have split:=card_sdiff_add_card_inter B A
  have common:(B∩A).card≤A.card:=card_le_card inter_subset_right
  have growth:=card_le_card diff
  have ledger:=rotation_four_ledger w bst valid fresh has
  change RotationCost T w+2*A.card≤4*recordsFrom t T h w+2*B.card at ledger
  change RotationCost T w≤4*recordsFrom t T h w+2*(U \ A).card
  omega

theorem sparse_phase_bill {T : BinaryTree Nat} {h : Height} {t : Nat} (w : List Nat)
    (bst : T.IsBST) (valid : Valid h T) (fresh : Cold h (t:Int) T) (has : ∀x∈w,x∈T) :
    RotationCost T w ≤ 6*recordsFrom t T h w + 2*((phaseKeys T w) \ (firmKeys h T)).card := by
  have := sparse_phase_bill_four w bst valid fresh has
  omega

end
#print axioms sparse_phase_bill_four
#print axioms sparse_phase_bill
end SplayTraversal.Physical.Date
