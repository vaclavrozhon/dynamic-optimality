import SplayLaminar.AtomChain
import SplayTraversal.FringeMatch
import Mathlib.Tactic

/-! A genuine retained pivot with an empty retained left daughter gives
an exact NearMatch on every clipped prefix of its surviving rank range.
Its unmatched positions are paid by true old frames and passive retirements
on its own row, independent of how many larger fresh frames were removed. -/
namespace SplayLaminar.Preorder
open SplayTree BinaryTree DequeSplay DequeSplay.Relaxed DequeSplay.StaticPath SplayTraversal.Physical
open SplayTraversal.Fringe Finset Classical
noncomputable section

theorem below_clip {hi N : Nat} (order : hi≤N) (lo : Nat) (T : BinaryTree Nat) :
    below hi (clip lo N T)=clip lo hi T := by
  induction T with
  | nil => rfl
  | node k l r il ir =>
    by_cases low : k<lo
    · simp [clip,low,ir]
    by_cases inside : k≤hi
    · have insideN := inside.trans order
      simp [clip,below,low,insideN.not_gt,inside.not_gt,inside,il,ir]
    · have high : hi<k := Nat.lt_of_not_ge inside
      by_cases pre : N<k <;> simp [clip,below,low,pre,high,inside,il]

theorem miss_filter (x N : Nat) (fs : List (Frame Nat)) (upper : ∀f∈fs,f.key≤N) :
    misses x N fs=((fs.map Frame.key).filter (fun y=>decide (y≤x))).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have ub := upper f List.mem_cons_self
    have tail := ih (fun a am=>upper _ (List.mem_cons_of_mem _ am))
    unfold misses at tail ⊢
    cases cmp : decide (f.key≤x) with
    | false =>
      have lt : x<f.key := by simp only [decide_eq_false_iff_not] at cmp;omega
      simpa [activePiece,lt,ub,cmp] using tail
    | true =>
      have no : ¬x<f.key := by simp only [decide_eq_true_eq] at cmp;omega
      simpa [activePiece,no,cmp] using tail

theorem near_price (m : NearMatch) : (nearKeys m).length=2*m.pairs+m.singles+1 := by
  induction m <;> simp [nearKeys,NearMatch.pairs,NearMatch.singles, *] <;> omega

namespace Execution
variable (H : Execution)
theorem frame_shape {t : Nat} (tm : t<H.dates) :
    (H.atDate t).hits=(H.frames t).reverse++[(H.row t).key] :=
  visited_native (H.native_bst tm) (H.native_has tm)

theorem frame_hit {t x : Nat} (tm : t<H.dates) (mem : x∈H.frames t) : x∈(H.atDate t).hits := by
  rw [H.frame_shape tm]
  exact List.mem_append_left _ (List.mem_reverse.2 mem)

theorem frame_facts {t : Nat} (tm : t<H.dates) : (H.frames t).Nodup ∧ (H.row t).key∉H.frames t := by
  have h : (H.atDate t).hits.Nodup := hits_nodup _ (H.native_bst tm) _
  rw [H.frame_shape tm,List.nodup_append] at h
  refine ⟨List.nodup_reverse.1 h.1,?_⟩
  intro yes
  exact h.2.2 _ (List.mem_reverse.2 yes) _ List.mem_cons_self rfl

theorem own_missing {R : Finset Nat} {t cap : Nat} (tm : t<H.dates)
    (retireLeft : ∀z∈R,z∉(H.row t).left)
    (bound : ∀f∈(descend (H.atDate t).state (H.row t).key).2,f.key≤cap) :
    misses (H.row t).key cap (descend (H.atDate t).state (H.row t).key).2≤
      ((H.frames t).filter (fun x=>decide (H.old t x))).length+(H.discarded R t).card := by
  rw [miss_filter _ _ _ bound]
  let x := (H.row t).key
  let fs := H.frames t
  let small := fs.filter (fun y=>decide (y≤x))
  let old := fs.filter (fun y=>decide (H.old t y))
  change small.length≤old.length+(H.discarded R t).card
  have sub : small.toFinset⊆old.toFinset ∪ H.discarded R t := by
    intro y ym
    obtain ⟨frame,bound⟩ := List.mem_filter.1 (List.mem_toFinset.1 ym)
    have hit := H.frame_hit tm frame
    by_cases was : H.old t y
    · exact mem_union_left _ (List.mem_toFinset.2 (List.mem_filter.2 ⟨frame,decide_eq_true was⟩))
    · have fresh := (H.fresh_iff tm hit).1 was
      have le : y≤x := of_decide_eq_true bound
      have lt : y<x := lt_of_le_of_ne le (fun eq=>(H.frame_facts tm).2 (by change x∈fs;exact eq ▸ frame))
      have bst := subtree_ordered (request_branch (H.row_mem tm)) H.inputBST
      have left : y∈(H.row t).left := by
        rcases mem_node_iff.1 fresh with eq|l|r
        · exact False.elim ((Nat.ne_of_lt lt) eq)
        · exact l
        · have greater : x<y := gt_of_IsBST_right _ _ _ bst r
          omega
      exact mem_union_right _ (mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (H.on_input tm hit)),
        .inl ⟨left,retireLeft⟩⟩)
  have diff := (card_le_card sub).trans (card_union_le _ _)
  rw [List.toFinset_card_of_nodup ((H.frame_facts tm).1.filter _),
    List.toFinset_card_of_nodup ((H.frame_facts tm).1.filter _)] at diff
  exact diff

theorem min_transition {R : Finset Nat} {t cap : Nat} (tm : t<H.dates) (inE : (H.row t).key≤cap)
    (retireLeft : ∀z∈R,z∉(H.row t).left) :
    ∃m : NearMatch,m.before=clip (H.row t).key cap (H.atDate t).state ∧
      m.after=clip ((H.row t).key+1) cap (splay (H.atDate t).state (H.row t).key) ∧
      m.sourceName=(H.row t).key ∧
      m.singles≤((H.frames t).filter (fun y=>decide (H.old t y))).length+(H.discarded R t).card+2 ∧
      (hitsIn (H.row t).key cap (H.atDate t).state (H.row t).key).length=2*m.pairs+m.singles+1 := by
  let x := (H.row t).key
  let T := (H.atDate t).state
  let N := T.toKeyList.sum+cap
  have capN : cap≤N := by dsimp [N];omega
  have xN := inE.trans capN
  have upper (f : Frame Nat) (fm : f∈(descend T x).2) : f.key≤N := by
    have frame : f.key∈H.frames t := List.mem_map_of_mem fm
    have key := visited_mem (H.frame_hit tm frame)
    have original : f.key∈T.toKeyList := mem_iff_mem_toKeyList.1 key
    exact (List.single_le_sum (fun a _=>Nat.zero_le a) _ original).trans (Nat.le_add_right _ _)
  obtain ⟨m,pre,post,pivot,singles,vol⟩ := actual_near T (H.native_bst tm) (H.native_has tm) xN
  have ord : m.before.Ordered := pre ▸ clip_order _ _ _ (H.native_bst tm)
  have shapes := m.near_shapes cap (pivot ▸ inE) ord
  have trim1 := m.near_singles cap
  have trim2 := m.mixed_le_one cap ord
  have omitted := H.own_missing tm retireLeft upper
  let a := m.nearCut cap
  have ante : a.before=clip x cap T := shapes.1.trans (pre ▸ below_clip capN x T)
  have out : a.after=clip (x+1) cap (splay T x) := shapes.2.trans (post ▸ below_clip capN (x+1) _)
  refine ⟨a,ante,out,(m.near_source cap).trans pivot,?_,?_⟩
  · change m.singles ≤ misses (H.row t).key N (descend (H.atDate t).state (H.row t).key).2+1 at singles
    change (m.nearCut cap).singles≤_
    omega
  · rw [own_left T (H.native_bst tm) (H.native_has tm) inE,←ante,near_spine]
    exact near_price a

#print axioms min_transition
end Execution
end
end SplayLaminar.Preorder
