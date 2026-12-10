import SplayTraversal.DateNative
import SplayTraversal.HistoricalRows
import SplayTraversal.DateRecords

/-! The outer key of a same-direction double rotation is a priority leaf
on its literal post-search subtree. Off the original search path this
property persists, so the next visit to such a leaf is a strict record. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary

def losses : List (Frame Nat) → List Nat
  | f::g::fs => if f.dir=g.dir then g.key::losses fs else losses fs
  | _ => []

theorem losses_sublist (fs : List (Frame Nat)) : (losses fs).Sublist (fs.map Frame.key) := by
  induction fs using List.twoStepInduction with
  | nil => rfl
  | singleton f => exact List.nil_sublist _
  | cons_cons f g fs ih =>
    by_cases same:f.dir=g.dir
    · simp only [losses,if_pos same,List.map_cons]
      exact (ih.cons₂ _).cons _
    · simp only [losses,if_neg same,List.map_cons]
      exact (ih.cons _).cons _

theorem losses_nodup {T : BinaryTree Nat} {x : Nat} (bst : T.IsBST) (has : x∈T) :
    (losses (descend T x).2).Nodup := by
  have h:=visited_nodup x bst
  rw [visited_native bst has] at h
  exact (List.nodup_reverse.1 (List.nodup_append.1 h).1).sublist (losses_sublist _)

theorem loss_seen {T : BinaryTree Nat} {x y : Nat} (bst : T.IsBST) (has : x∈T)
    (m : y∈losses (descend T x).2) : y∈visited T x := by
  rw [visited_native bst has]
  exact List.mem_append_left _ (List.mem_reverse.2 ((losses_sublist _).subset m))

private theorem loss_as_group {y : Nat} (fs : List (Frame Nat)) (m : y∈losses fs) :
    ∃d a u v,Group.paired a u y v ∈ groups d fs := by
  induction fs using List.twoStepInduction with
  | nil => simp [losses] at m
  | singleton f => simp [losses] at m
  | cons_cons f g fs ih =>
    by_cases same : f.dir=g.dir
    · rw [losses,if_pos same,List.mem_cons] at m
      rcases m with rfl|later
      · refine ⟨f.dir,f.key,f.sibling,g.sibling,List.mem_append_left _ ?_⟩
        simp [markPair,same]
      · obtain ⟨d,a,u,v,old⟩:=ih later
        exact ⟨d,a,u,v,List.mem_append_right _ old⟩
    · rw [losses,if_neg same] at m
      obtain ⟨d,a,u,v,old⟩:=ih m
      exact ⟨d,a,u,v,List.mem_append_right _ old⟩

theorem native_loser_firm {h T v x y} (bst : T.IsBST) (has : x∈T) (fresh : Cold h v T)
    (ok : Valid h T) (lost : y∈losses (descend T x).2) :
    Firm (paint h v T x) (splay T x) y := by
  obtain ⟨a⟩:=after bst has fresh ok
  obtain ⟨d,k,u,w,mem⟩:=loss_as_group _ lost
  obtain ⟨_,stamp,lowU,lowW⟩:=group_inputs d _ a.frame _ mem
  rw [a.shape]
  cases d with
  | L =>
    obtain ⟨s,t⟩:=locate_group .L a.right _ mem
    refine ⟨u,w,.right (nested_subtree (.right .root) t),?_,?_⟩
    · simpa only [stamp] using lowU.1
    · simpa only [stamp] using lowW.1
  | R =>
    obtain ⟨s,t⟩:=locate_group .R a.left _ mem
    refine ⟨w,u,.left (nested_subtree (.left .root) t),?_,?_⟩
    · simpa only [stamp] using lowW.1
    · simpa only [stamp] using lowU.1

theorem firm_survives {h T v x y} (bst : T.IsBST) (has : x∈T) (prior : Firm h T y)
    (absent : y∉visited T x) : Firm (paint h v T x) (splay T x) y := by
  obtain ⟨l,r,whereY,lc,rc⟩:=prior
  have miss : x∉(.node y l r : BinaryTree Nat) := fun xm=>absent ((hit_root_iff bst has whereY).2 xm)
  have same : ∀z∈(.node y l r : BinaryTree Nat),h z=paint h v T x z :=
    fun z zm=>by simp [paint,missed_keys bst has whereY miss zm]
  refine ⟨l,r,ordinary_frozen bst has whereY miss,?_,?_⟩
  · rw [←same y Mem.here]
    exact cold_congr (fun z zm=>same z (.left zm)) lc
  · rw [←same y Mem.here]
    exact cold_congr (fun z zm=>same z (.right zm)) rc

#print axioms native_loser_firm
end SplayTraversal.Physical.Date
