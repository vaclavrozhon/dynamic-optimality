module
public import SplayLaminar.Native
public import SplayLaminar.Avoid231
import Mathlib.Tactic

/-! Split every actual row into fresh names of its Q-subtree and honest
historical frames. The equality is exact and remains valid on any
subset of dates. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayTraversal.Physical Finset Classical
noncomputable section

theorem hits_nodup (T : BinaryTree Nat) (bst : T.IsBST) (x : Nat) : (visited T x).Nodup := by
  induction T with
  | nil => exact .nil
  | node k l r il ir =>
    by_cases eq : x=k
    · simp [visited,eq]
    by_cases less : x<k
    · simp only [visited,if_neg eq,if_pos less,List.nodup_cons]
      exact ⟨fun m=>(lt_irrefl k) (lt_of_IsBST_left _ _ _ bst (visited_mem m)),
        il (IsBST_left_of_IsBST bst)⟩
    · simp only [visited,if_neg eq,if_neg less,List.nodup_cons]
      exact ⟨fun m=>(lt_irrefl k) (gt_of_IsBST_right _ _ _ bst (visited_mem m)),
        ir (IsBST_right_of_IsBST bst)⟩

namespace Execution
variable (H : Execution)
theorem native_bst {t : Nat} (tm : t<H.dates) : (H.atDate t).state.IsBST := by
  have eq := H.state_agrees ⟨t,tm⟩
  change (H.atDate t).state=_ at eq
  rw [eq]
  exact seq_bst H.initialBST _ _

theorem native_has {t : Nat} (tm : t<H.dates) : (H.row t).key∈(H.atDate t).state := by
  have eq := H.state_agrees ⟨t,tm⟩
  change (H.atDate t).state=_ at eq
  rw [eq]
  exact seq_member ((H.same _).2 (request_in (H.row_mem tm))) _ _

theorem self_not_old {t : Nat} (tm : t<H.dates) : ¬H.old t (H.row t).key := by
  rintro ⟨u,ut,eq⟩
  exact (Nat.ne_of_lt ut) (H.row_injective (ut.trans tm) tm eq)

theorem fresh_iff {t x : Nat} (tm : t<H.dates) (hit : x∈(H.atDate t).hits) :
    ¬H.old t x ↔ x∈(H.row t).tree := by
  constructor
  · intro fresh
    obtain ⟨u,um,eq⟩ := H.query_date (H.on_input tm hit)
    rcases lt_trichotomy u t with ut|ut|tu
    · exact False.elim (fresh ⟨u,ut,eq⟩)
    · subst u;exact eq ▸ request_key _
    · exact eq ▸ H.future tu um (eq ▸ hit)
  · intro inside
    rintro ⟨u,ut,ux⟩
    exact (H.after ut tm).1 (ux ▸ inside)

def freshNames (t : Nat) := ((H.atDate t).hits.filter (fun x=>decide (¬H.old t x))).toFinset

theorem mem_fresh {t x : Nat} (tm : t<H.dates) :
    x∈H.freshNames t ↔ x∈(H.atDate t).hits ∧ x∈(H.row t).tree := by
  simp only [freshNames,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_congr_right (fun h=>H.fresh_iff tm h)

theorem exact_row_cost {t : Nat} (tm : t<H.dates) :
    (H.atDate t).hits.length=(H.freshNames t).card+
      ((H.frames t).filter (fun x=>decide (H.old t x))).length := by
  let h := (H.atDate t).hits
  let old := fun x=>decide (H.old t x)
  have rootNew : old (H.row t).key=false := decide_eq_false (H.self_not_old tm)
  have shape : h=(H.frames t).reverse++[(H.row t).key] :=
    visited_native (H.native_bst tm) (H.native_has tm)
  have oldEq : (h.filter old).length=((H.frames t).filter old).length := by
    rw [shape,List.filter_append,List.filter_reverse]
    simp [rootNew]
  have nodup : h.Nodup := hits_nodup _ (H.native_bst tm) _
  have fresh_count : (H.freshNames t).card=(h.filter (fun x=>!old x)).length := by
    unfold freshNames
    have e : (fun x=>decide (¬H.old t x))=(fun x=>!(old x)) := by
      funext x;simp [old]
    rw [e,List.toFinset_card_of_nodup (nodup.filter _)]
  calc
    h.length = (h.filter (fun x=>!old x)).length+(h.filter old).length := by
      simpa [List.countP_eq_length_filter,Nat.add_comm] using (List.length_eq_countP_add_countP old (l:=h))
    _ = _ := by rw [←fresh_count,oldEq]

theorem split_cost {K : Finset Nat} (valid : K⊆H.allRows) :
    H.rowCost K=(∑t∈K,(H.freshNames t).card)+H.historical K := by
  unfold rowCost historical
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun t tm=>H.exact_row_cost (mem_range.1 (valid tm)))

#print axioms fresh_iff
#print axioms split_cost
end Execution
end
end SplayLaminar.Preorder
