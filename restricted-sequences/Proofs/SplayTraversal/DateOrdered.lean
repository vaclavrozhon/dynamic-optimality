import SplayTraversal.DateSix
import Splay.PathRank
import Splay.PathClass

/-! Mandatory-date records for an ordinary successful Splay sequence over
an arbitrary linearly ordered key type, via its concrete finite inorder rank. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary SplayPath SplaySearch
noncomputable section

/-- Run the actual strict timestamp statistic on the same tree shape with
its dictionary keys replaced by their one-based inorder positions. -/
def orderedRecords {α : Type} [LinearOrder α] (T : BinaryTree α) (w : List α) : Nat :=
  let rank:=Rank.rank T.toKeyList
  records (T.map rank) (w.map rank)

private theorem strictNames {α : Type} [LinearOrder α] (xs : List α)
    (sorted : xs.Pairwise (·<·)) : ∀x∈xs,∀y∈xs,x<y→Rank.rank xs x<Rank.rank xs y := by
  intro x hx y hy xy
  have ix:=List.idxOf_lt_length_iff.mpr hx
  have iy:=List.idxOf_lt_length_iff.mpr hy
  have ax:=List.getElem_idxOf ix
  have ay:=List.getElem_idxOf iy
  have order:xs.idxOf x<xs.idxOf y:=by
    rcases Nat.lt_trichotomy (xs.idxOf x) (xs.idxOf y) with a|a|a
    · exact a
    · have eq:xs[xs.idxOf x]=xs[xs.idxOf y] :=by simp only [a]
      exact (ne_of_lt xy (ax.symm.trans (eq.trans ay))).elim
    · have reverse:=sorted.rel_getElem_of_lt iy ix a
      rw [ax,ay] at reverse;exact (lt_asymm xy reverse).elim
  simpa [Rank.rank] using order

theorem rank_transport {α : Type} [LinearOrder α]
    (T : BinaryTree α) (w : List α) (bst : T.IsBST) (has : ∀x∈w,x∈T) :
    let f := Rank.rank T.toKeyList
    (T.map f).IsBST ∧ (∀x∈w.map f,x∈T.map f) ∧
      VisitCost (T.map f) (w.map f)=VisitCost T w := by
  dsimp only
  let S:=T.toKeyList
  let f:=Rank.rank S
  have sorted: S.Pairwise (·<·):=(IsBST_iff_toKeyList_sorted T).mp bst
  have mon:=strictNames S sorted
  constructor
  · rw [IsBST_iff_toKeyList_sorted,Rank.map_keys,List.pairwise_map]
    exact sorted.imp_of_mem (fun hx hy lt=>mon _ hx _ hy lt)
  constructor
  · intro y hy
    obtain ⟨x,hm,rfl⟩:=List.mem_map.mp hy
    apply mem_iff_mem_toKeyList.mpr
    rw [Rank.map_keys]
    exact List.mem_map_of_mem (f:=f) (mem_iff_mem_toKeyList.mp (has x hm))
  · let tagged:=w.map (fun x=>(End.left,x))
    have all:=Rank.all_visits f S T tagged mon (fun _ m=>mem_iff_mem_toKeyList.mp m)
      (by intro e he;obtain ⟨x,xm,rfl⟩:=List.mem_map.mp he;exact mem_iff_mem_toKeyList.mp (has x xm))
    simpa [SplayPath.visits_untag,tagged,Rank.word,List.map_map,Function.comp_def,S,f] using all

theorem ordered_strict_record_visits {α : Type} [LinearOrder α] (T : BinaryTree α) (w : List α)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) :
    orderedRecords T w ≤ VisitCost T w ∧ VisitCost T w ≤ 6*orderedRecords T w+w.length ∧
      6*orderedRecords T w+w.length ≤ 7*orderedRecords T w := by
  obtain ⟨b,m,v⟩:=rank_transport T w bst successful
  simpa [orderedRecords,v] using strict_record_visits_seven _ _ b m

theorem ordered_strict_record_rotation {α : Type} [LinearOrder α] (T : BinaryTree α) (w : List α)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) :
    RotationCost T w ≤ 6*orderedRecords T w := by
  have upper:=(ordered_strict_record_visits T w bst successful).2.1
  rw [visit_eq] at upper
  omega

theorem ordered_strict_record_sequence_cost {α : Type} [LinearOrder α] (T : BinaryTree α)
    (w : List α) (bst : T.IsBST) (successful : ∀x∈w,x∈T) :
    splay.sequence_cost T w.get ≤ 6*(orderedRecords T w : ℝ) := by
  rw [←rotation_cost_eq_sequence T w bst successful]
  exact_mod_cast ordered_strict_record_rotation T w bst successful

#print axioms ordered_strict_record_sequence_cost
#print axioms ordered_strict_record_visits
end
end SplayTraversal.Physical.Date
