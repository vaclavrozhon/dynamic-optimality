import SplaySplit.PerturbedBlocks
import SplayTraversal.DateFirmArrival

/-! Exact physical geometry of optional source-parent single rotations.
All statements below use a packing of the actual successful search path.
No abstract rearrangement of BST keys is allowed. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe

namespace Packing
variable {α : Type}

def finish [LinearOrder α] (p : Packing α) (T : BinaryTree α) (x : α) :=
  p.run (descend T x).1

theorem finish_keys [LinearOrder α] {T : BinaryTree α} {x : α}
    (p : Packing α) (path : p.frames = (descend T x).2) :
    (p.finish T x).toKeyList = T.toKeyList := by
  rw [finish,run_keys,path,descend_preserves_tree]

theorem finish_bst [LinearOrder α] {T : BinaryTree α} {x : α}
    (p : Packing α) (path : p.frames = (descend T x).2) (bst : T.IsBST) :
    (p.finish T x).IsBST := IsBST_of_toKeyList_eq (p.finish_keys path) bst

theorem finish_groups [LinearOrder α] {T : BinaryTree α} {x : α}
    (p : Packing α) (bst : T.IsBST) (has : x ∈ T) :
    ∃ l r, (descend T x).1 = .node x l r ∧
      p.finish T x = .node x ((p.groups .R).foldl (place .R) l)
        ((p.groups .L).foldl (place .L) r) := by
  obtain ⟨l,r,found⟩ := descend_contains' T x bst has
  exact ⟨l,r,found,by rw [finish,found,run_groups]⟩

private theorem payload {b s : BinaryTree α} {x : α} (inside : x ∈ s) (miss : x ∉ b)
    (fs : List (Frame α)) (whole : WholeSubtree b (reassemble s fs)) :
    WholeSubtree b s ∨ ∃ f ∈ fs, WholeSubtree b f.sibling := by
  induction fs generalizing s with
  | nil => exact .inl whole
  | cons f rest ih =>
    rcases f with ⟨d,k,v⟩
    rw [reassemble_cons] at whole
    have mem : x ∈ ((⟨d,k,v⟩ : Frame α).attach s) := by
      cases d
      · exact .left inside
      · exact .right inside
    rcases ih mem whole with h | ⟨g,gr,bg⟩
    · cases d with
      | L =>
        cases h with
        | root => exact False.elim (miss mem)
        | left hb => exact .inl hb
        | right hb => exact .inr ⟨_,List.mem_cons_self,hb⟩
      | R =>
        cases h with
        | root => exact False.elim (miss mem)
        | left hb => exact .inr ⟨_,List.mem_cons_self,hb⟩
        | right hb => exact .inl hb
    · exact .inr ⟨g,List.mem_cons_of_mem _ gr,bg⟩

private def Stored (b l r : BinaryTree α) (p : Packing α) : Prop :=
  WholeSubtree b l ∨ WholeSubtree b r ∨ ∃ f ∈ p.frames, WholeSubtree b f.sibling

private theorem frozen_up (b : BinaryTree α) (x : α) (l r : BinaryTree α)
    (p : Packing α) (stored : Stored b l r p) :
    WholeSubtree b (p.run (.node x l r)) := by
  induction p generalizing l r with
  | done =>
    rcases stored with h | h | ⟨_,none,_⟩
    · exact .left h
    · exact .right h
    · simp [frames] at none
  | zig f p ih =>
    rcases f with ⟨d,k,v⟩
    cases d <;>
      (apply ih
       rcases stored with h | h | ⟨g,mem,h⟩
       · first | exact .inl h | exact .inl (.right h)
       · first | exact .inr (.inl h) | exact .inr (.inl (.left h))
       · rcases List.mem_cons.mp mem with rfl | tail
         · first | exact .inl (.left h) | exact .inr (.inl (.right h))
         · exact .inr (.inr ⟨g,tail,h⟩))
  | double f g p ih =>
    rcases f with ⟨d,a,u⟩
    rcases g with ⟨e,k,v⟩
    cases d <;> cases e <;>
      (apply ih
       rcases stored with h | h | ⟨j,mem,h⟩
       · first | exact .inl h | exact .inl (.right h)
       · first | exact .inr (.inl h) | exact .inr (.inl (.left h))
       · rcases List.mem_cons.mp mem with rfl | tail
         · first
           | exact .inl (.left h)
           | exact .inr (.inl (.right h))
           | exact .inl (.left (.right h))
           | exact .inr (.inl (.right (.left h)))
         · rcases List.mem_cons.mp tail with rfl | tail
           · first
             | exact .inl (.left h)
             | exact .inr (.inl (.right h))
             | exact .inl (.left (.left h))
             | exact .inr (.inl (.right (.right h)))
           · exact .inr (.inr ⟨j,tail,h⟩))

/-- Every untouched physical payload remains a literal rooted subtree. -/
theorem frozen [LinearOrder α] {b T : BinaryTree α} {x : α}
    (p : Packing α) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (has : x ∈ T) (whole : WholeSubtree b T) (miss : x ∉ b) :
    WholeSubtree b (p.finish T x) := by
  obtain ⟨l,r,atX⟩ := descend_contains' T x bst has
  have re := descend_preserves_tree T x
  rw [atX,←path] at re
  rw [←re] at whole
  have held := payload (s := .node x l r) Mem.here miss p.frames whole
  rw [finish,atX]
  apply frozen_up
  rcases held with here | frame
  · cases here with
    | root => exact False.elim (miss Mem.here)
    | left hb => exact .inl hb
    | right hb => exact .inr (.inl hb)
  · exact .inr (.inr frame)

/-- All single-frame winners, including paid singles, supply the same
literal between-key subtree certificate as ordinary Splay winners. -/
theorem fresh_cover {T : BinaryTree Nat} {x y : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (has : x ∈ T) (d : Dir)
    (winner : y ∈ ((p.groups d).map SplayTraversal.Physical.Group.winner)) :
    Nonempty (Covered (p.finish T x) y x) := by
  obtain ⟨l,r,_,shape⟩ := p.finish_groups bst has
  have ord := p.finish_bst path bst
  rw [shape] at ord ⊢
  cases d with
  | L =>
    apply left_marker ord
    rw [contour_fold]
    exact List.mem_append_left _ (List.mem_reverse.mpr winner)
  | R =>
    apply right_marker ord
    rw [contour_fold]
    exact List.mem_append_left _ (List.mem_reverse.mpr winner)

theorem group_inputs {h v} (p : Packing Nat) (d : Dir)
    (good : ∀ f ∈ p.frames, Date.FrameOK h v f) :
    ∀ g ∈ p.groups d, Date.GroupOK h v g := by
  induction p with
  | done => simp [groups]
  | zig f p ih =>
    have tail := ih (fun g gm => good g (by simp [frames,gm]))
    have head := Date.group_inputs d [f] (fun g gm => good g (by simp [frames] at gm ⊢; tauto))
    intro g gm
    rcases List.mem_append.mp gm with first | later
    · exact head g (by simpa [SplayTraversal.Physical.groups] using first)
    · exact tail g later
  | double f g p ih =>
    have tail := ih (fun j jm => good j (by simp [frames,jm]))
    have head := Date.group_inputs d [f,g] (fun j jm => good j (by simp [frames] at jm ⊢; tauto))
    intro j jm
    rcases List.mem_append.mp jm with first | later
    · exact head j (by simpa [SplayTraversal.Physical.groups] using first)
    · exact tail j later

theorem row_valid {h T v x} (p : Packing Nat) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (has : x ∈ T) (fresh : Date.Cold h v T) (ok : Date.Valid h T) :
    Date.Valid (Date.paint h v T x) (p.finish T x) := by
  obtain ⟨a⟩ := Date.after bst has fresh ok
  have frames : ∀ f ∈ p.frames, Date.FrameOK (Date.paint h v T x) v f := path ▸ a.frame
  have l := Date.fold_valid .R _ a.left ⟨.cold a.baseL.1,a.baseL.2⟩ (p.group_inputs .R frames)
  have r := Date.fold_valid .L _ a.right ⟨.cold a.baseR.1,a.baseR.2⟩ (p.group_inputs .L frames)
  rw [finish,a.center,run_groups]
  exact ⟨⟨.R,by simpa only [a.source] using l.1⟩,
    ⟨.L,by simpa only [a.source] using r.1⟩,l.2,r.2⟩

theorem losses_sublist (p : Packing Nat) : p.losses.Sublist (p.frames.map Frame.key) := by
  induction p with
  | done => rfl
  | zig f p ih => exact ih.cons _
  | double f g p ih =>
    by_cases same : f.dir = g.dir
    · simp only [losses,if_pos same,frames,List.map_cons]
      exact (ih.cons₂ _).cons _
    · simp only [losses,if_neg same,frames,List.map_cons]
      exact (ih.cons _).cons _

theorem losses_nodup {T : BinaryTree Nat} {x : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T) :
    p.losses.Nodup := by
  have h := visited_nodup x bst
  rw [visited_native bst has,←path] at h
  exact (List.nodup_reverse.1 (List.nodup_append.1 h).1).sublist p.losses_sublist

theorem loss_seen {T : BinaryTree Nat} {x y : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (lost : y ∈ p.losses) : y ∈ visited T x := by
  rw [visited_native bst has,←path]
  exact List.mem_append_left _ (List.mem_reverse.2 (p.losses_sublist.subset lost))

private theorem loss_as_group {y : Nat} (p : Packing Nat) (m : y ∈ p.losses) :
    ∃ d a u v, SplayTraversal.Physical.Group.paired a u y v ∈ p.groups d := by
  induction p with
  | done => simp [losses] at m
  | zig f p ih =>
    obtain ⟨d,a,u,v,old⟩ := ih m
    exact ⟨d,a,u,v,List.mem_append_right _ old⟩
  | double f g p ih =>
    by_cases same : f.dir = g.dir
    · rw [losses,if_pos same,List.mem_cons] at m
      rcases m with rfl | later
      · refine ⟨f.dir,f.key,f.sibling,g.sibling,List.mem_append_left _ ?_⟩
        simp [markPair,same]
      · obtain ⟨d,a,u,v,old⟩ := ih later
        exact ⟨d,a,u,v,List.mem_append_right _ old⟩
    · rw [losses,if_neg same] at m
      obtain ⟨d,a,u,v,old⟩ := ih m
      exact ⟨d,a,u,v,List.mem_append_right _ old⟩

theorem loser_firm {h T v x y}
    (p : Packing Nat) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (has : x ∈ T) (fresh : Date.Cold h v T) (ok : Date.Valid h T)
    (lost : y ∈ p.losses) : Date.Firm (Date.paint h v T x) (p.finish T x) y := by
  obtain ⟨a⟩ := Date.after bst has fresh ok
  obtain ⟨d,k,u,w,mem⟩ := p.loss_as_group lost
  have frames : ∀ f ∈ p.frames, Date.FrameOK (Date.paint h v T x) v f := path ▸ a.frame
  obtain ⟨_,stamp,lowU,lowW⟩ := p.group_inputs d frames _ mem
  rw [finish,a.center,run_groups]
  cases d with
  | L =>
    obtain ⟨s,t⟩ := locate_group .L a.right _ mem
    refine ⟨u,w,.right (nested_subtree (.right .root) t),?_,?_⟩
    · simpa only [stamp] using lowU.1
    · simpa only [stamp] using lowW.1
  | R =>
    obtain ⟨s,t⟩ := locate_group .R a.left _ mem
    refine ⟨w,u,.left (nested_subtree (.left .root) t),?_,?_⟩
    · simpa only [stamp] using lowW.1
    · simpa only [stamp] using lowU.1

theorem firm_survives {h T v x y}
    (p : Packing Nat) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (has : x ∈ T) (prior : Date.Firm h T y)
    (absent : y ∉ visited T x) : Date.Firm (Date.paint h v T x) (p.finish T x) y := by
  obtain ⟨l,r,whereY,lc,rc⟩ := prior
  have miss : x ∉ (.node y l r : BinaryTree Nat) :=
    fun xm => absent ((hit_root_iff bst has whereY).2 xm)
  have same : ∀ z ∈ (.node y l r : BinaryTree Nat), h z = Date.paint h v T x z :=
    fun z zm => by simp [Date.paint,missed_keys bst has whereY miss zm]
  refine ⟨l,r,p.frozen path bst has whereY miss,?_,?_⟩
  · rw [←same y Mem.here]
    exact Date.cold_congr (fun z zm => same z (.left zm)) lc
  · rw [←same y Mem.here]
    exact Date.cold_congr (fun z zm => same z (.right zm)) rc

end Packing
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.finish_keys
#print axioms SplaySplit.Perturbed.Packing.frozen
#print axioms SplaySplit.Perturbed.Packing.fresh_cover
#print axioms SplaySplit.Perturbed.Packing.row_valid
#print axioms SplaySplit.Perturbed.Packing.loser_firm
#print axioms SplaySplit.Perturbed.Packing.firm_survives
