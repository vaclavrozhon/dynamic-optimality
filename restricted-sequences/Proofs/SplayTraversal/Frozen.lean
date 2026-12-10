module
public import SplayTraversal.PhysicalGroups
public import Splay.InitialSubtree

/-! Off-path subtrees stay literally unchanged in the ordinary bottom-up
Splay operation. A nonempty frozen subtree is hit exactly when the
successful query lies in it. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {α : Type}

private theorem payload {b s : BinaryTree α} {x : α} (inside : x∈s) (miss : x∉b)
    (fs : List (Frame α)) (whole : WholeSubtree b (reassemble s fs)) :
    WholeSubtree b s ∨ ∃ f∈fs, WholeSubtree b f.sibling := by
  induction fs generalizing s with
  | nil => exact .inl whole
  | cons f rest ih =>
    rcases f with ⟨d,k,v⟩
    rw [reassemble_cons] at whole
    have mem : x∈ ((⟨d,k,v⟩ : Frame α).attach s) := by
      cases d
      · exact mem_node_iff.mpr (.inr (.inl inside))
      · exact mem_node_iff.mpr (.inr (.inr inside))
    rcases ih mem whole with h|⟨g,gr,bg⟩
    · cases d with
      | L =>
        change WholeSubtree b (.node k s v) at h
        cases h with
        | root => exact False.elim (miss mem)
        | left hb => exact .inl hb
        | right hb => exact .inr ⟨_,List.mem_cons_self,hb⟩
      | R =>
        change WholeSubtree b (.node k v s) at h
        cases h with
        | root => exact False.elim (miss mem)
        | left hb => exact .inr ⟨_,List.mem_cons_self,hb⟩
        | right hb => exact .inl hb
    · exact .inr ⟨g,List.mem_cons_of_mem _ gr,bg⟩

private def Stored (b l r : BinaryTree α) (fs : List (Frame α)) : Prop :=
  WholeSubtree b l ∨ WholeSubtree b r ∨ ∃ f∈fs, WholeSubtree b f.sibling

private theorem frozen_up (b : BinaryTree α) (x : α) (l r : BinaryTree α)
    (fs : List (Frame α)) (stored : Stored b l r fs) : WholeSubtree b (splayUp (.node x l r) fs) := by
  induction fs using List.twoStepInduction generalizing l r with
  | nil =>
    rcases stored with h|h|⟨_,none,_⟩
    · exact .left h
    · exact .right h
    · simp at none
  | singleton f =>
    rcases f with ⟨d,k,v⟩
    rcases stored with h|h|⟨g,gs,h⟩
    · cases d <;> solve | exact .left h | exact .left (.right h)
    · cases d <;> solve | exact .right h | exact .right (.left h)
    · obtain rfl := List.mem_singleton.mp gs
      cases d <;> solve | exact .right (.right h) | exact .left (.left h)
  | cons_cons f g fs ih =>
    rcases f with ⟨d,a,u⟩
    rcases g with ⟨e,k,v⟩
    cases d <;> cases e <;>
      (apply ih
       rcases stored with h|h|⟨j,mem,h⟩
       · solve | exact .inl h | exact .inl (.right h)
       · solve | exact .inr (.inl h) | exact .inr (.inl (.left h))
       · rcases List.mem_cons.mp mem with rfl|tail
         · first
           | exact .inl (.left h)
           | exact .inr (.inl (.right h))
           | exact .inl (.left (.right h))
           | exact .inr (.inl (.right (.left h)))
         · rcases List.mem_cons.mp tail with rfl|tail
           · first
             | exact .inl (.left h)
             | exact .inr (.inl (.right h))
             | exact .inl (.left (.left h))
             | exact .inr (.inl (.right (.right h)))
           · exact .inr (.inr ⟨j,tail,h⟩))

theorem ordinary_frozen [LinearOrder α] {b t : BinaryTree α} {x : α}
    (bst : t.IsBST) (has : x∈t) (whole : WholeSubtree b t) (miss : x∉b) :
    WholeSubtree b (splay t x) := by
  obtain ⟨l,r,atX⟩:=descend_contains' t x bst has
  rcases h : descend t x with ⟨s,fs⟩
  rw [h] at atX
  change s=.node x l r at atX
  subst s
  have src := descend_preserves_tree t x
  rw [h] at src
  rw [← src] at whole
  have held:=payload (s:=.node x l r) Mem.here miss fs whole
  simp only [splay,h]
  apply frozen_up
  rcases held with here|frame
  · cases here with
    | root => exact False.elim (miss Mem.here)
    | left hb => exact .inl hb
    | right hb => exact .inr (.inl hb)
  · exact .inr (.inr frame)

#print axioms ordinary_frozen
end SplayTraversal.Physical
