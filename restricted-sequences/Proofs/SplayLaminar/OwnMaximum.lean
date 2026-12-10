import SplayLaminar.OwnMinimum
import Splay.PathMirrorShapes
import Mathlib.Tactic

/-! Clipping a genuine maximum row in reflected coordinates preserves
the two native physical states, the exact pair count, and the original
historical charges. No condition on the reflected query order is used. -/
namespace SplayLaminar.Preorder
open SplayTree BinaryTree DequeSplay DequeSplay.Relaxed DequeSplay.StaticPath SplayTraversal.Physical
open SplayTraversal.Fringe Finset Classical
noncomputable section

theorem reflected_misses {x N : Nat} (fs : List (Frame Nat)) (xn : x≤N) (bounded : ∀f∈fs,f.key≤N) :
    misses (N-x) N (fs.map (invFrame N))=((fs.map Frame.key).filter (fun y=>decide (x≤y))).length := by
  rw [miss_filter _ _ _ (by
    intro f fm
    obtain ⟨q,_,rfl⟩:=List.mem_map.1 fm
    exact Nat.sub_le ..)]
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have fn:=bounded f List.mem_cons_self
    have tail:=ih (fun q h=>bounded q (List.mem_cons_of_mem _ h))
    have eq:(N-f.key≤N-x) ↔ x≤f.key:=by omega
    by_cases h:x≤f.key <;> simp [invFrame,eq,h] at tail ⊢ <;> omega

namespace Execution
variable (H : Execution)

theorem max_missing {R : Finset Nat} {t : Nat} (tm : t<H.dates)
    (retireRight : ∀z∈R,z∉(H.row t).right) :
    ((H.frames t).filter (fun y=>decide ((H.row t).key≤y))).length ≤
      ((H.frames t).filter (fun x=>decide (H.old t x))).length+(H.discarded R t).card := by
  let x:=(H.row t).key
  let fs:=H.frames t
  let large:=fs.filter (fun y=>decide (x≤y))
  let old:=fs.filter (fun y=>decide (H.old t y))
  change large.length≤old.length+(H.discarded R t).card
  have sub : large.toFinset⊆old.toFinset ∪ H.discarded R t := by
    intro y ym
    obtain ⟨frame,bound⟩:=List.mem_filter.1 (List.mem_toFinset.1 ym)
    have hit:=H.frame_hit tm frame
    by_cases was : H.old t y
    · exact mem_union_left _ (List.mem_toFinset.2 (List.mem_filter.2 ⟨frame,decide_eq_true was⟩))
    · have fresh:=(H.fresh_iff tm hit).1 was
      have le:x≤y:=of_decide_eq_true bound
      have lt:x<y:=lt_of_le_of_ne le (fun eq=>(H.frame_facts tm).2 (by change x∈fs;exact eq.symm ▸ frame))
      have bst:=subtree_ordered (request_branch (H.row_mem tm)) H.inputBST
      have right:y∈(H.row t).right := by
        rcases mem_node_iff.1 fresh with eq|l|r
        · exact False.elim (lt.ne eq.symm)
        · have sl:=lt_of_IsBST_left _ _ _ bst l
          change y<x at sl
          omega
        · exact r
      exact mem_union_right _ (mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (H.on_input tm hit)),
        .inr ⟨right,retireRight⟩⟩)
  have bill:=(card_le_card sub).trans (card_union_le _ _)
  rw [List.toFinset_card_of_nodup ((H.frame_facts tm).1.filter _),
    List.toFinset_card_of_nodup ((H.frame_facts tm).1.filter _)] at bill
  exact bill

theorem max_transition {R : Finset Nat} {t N lo : Nat} (tm : t<H.dates) (inE : lo≤(H.row t).key)
    (bounded : ∀k∈(H.atDate t).state,k≤N) (retireRight : ∀z∈R,z∉(H.row t).right) :
    ∃m : NearMatch,m.before=clip (N-(H.row t).key) (N-lo) (invT N (H.atDate t).state) ∧
      m.after=clip (N-(H.row t).key+1) (N-lo) (invT N (splay (H.atDate t).state (H.row t).key)) ∧
      m.sourceName=N-(H.row t).key ∧
      m.singles≤((H.frames t).filter (fun y=>decide (H.old t y))).length+(H.discarded R t).card+2 ∧
      (hitsIn lo (H.row t).key (H.atDate t).state (H.row t).key).length=2*m.pairs+m.singles+1 := by
  let T:=(H.atDate t).state
  let x:=(H.row t).key
  have bst : T.IsBST:=H.native_bst tm
  have has : x∈T:=H.native_has tm
  have bound : ∀k∈T,k≤N:=bounded
  have xN:=bound x has
  have lN:=inE.trans xN
  have bst':=(inv_bst bst bound)
  have has': N-x∈invT N T:=by
    rw [mem_iff_mem_toKeyList,inv_keys]
    exact List.mem_map.2 ⟨x,List.mem_reverse.2 (mem_iff_mem_toKeyList.1 has),rfl⟩
  have xle:N-x≤N-lo:=by change lo≤x at inE;omega
  obtain ⟨m,pre,post,pivot,singles,_⟩:=actual_near (invT N T) bst' has' (Nat.sub_le N x)
  have ord : m.before.Ordered:=pre ▸ clip_order _ _ _ bst'
  have shapes:=m.near_shapes (N-lo) (pivot ▸ xle) ord
  let a:=m.nearCut (N-lo)
  have ante : a.before=clip (N-x) (N-lo) (invT N T) := shapes.1.trans (pre ▸ below_clip (Nat.sub_le ..) _ _)
  have out : a.after=clip (N-x+1) (N-lo) (invT N (splay T x)) := by
    rw [←inv_splay xN bound]
    exact shapes.2.trans (post ▸ below_clip (Nat.sub_le ..) _ _)
  have frames:=search_facts x T bst
  have fb:∀f∈(descend T x).2,f.key≤N:=fun f fm=>bound _ (frames.keys f fm)
  rw [inv_descend xN bound,reflected_misses _ xN fb] at singles
  have skipped:=H.max_missing tm retireRight
  change ((descend T x).2.map Frame.key |>.filter (fun y=>decide (x≤y))).length≤_ at skipped
  have few:=m.near_singles (N-lo)
  have mixed:=m.mixed_le_one (N-lo) ord
  refine ⟨a,ante,out,(m.near_source _).trans pivot,by change (m.nearCut _).singles≤_;omega,?_⟩
  have hit:=congrArg List.length (inv_hits (lo:=lo) (hi:=x) T xN xN lN bound)
  simp only [List.length_map] at hit
  rw [←hit,own_left _ bst' has' xle,←ante,near_spine]
  exact near_price a

#print axioms max_transition
end Execution
end
end SplayLaminar.Preorder
