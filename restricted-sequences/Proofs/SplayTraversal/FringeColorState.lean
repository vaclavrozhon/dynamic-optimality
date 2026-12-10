import SplayTraversal.FringeColorBill

namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

def supportSurface {m : Nat} (U : Finset Nat) (T : BinaryTree Nat) (w : Fin m→Nat)
    (t : Fin (m+1)) (lo hi : Nat) := surfaceSet (clip lo hi (splaySeq T w t))∩U

noncomputable def supportBad {m : Nat} (U : Finset Nat) (T : BinaryTree Nat) (w : Fin m→Nat)
    (t : Fin (m+1)) (lo hi : Nat) := badSet T w t lo hi∩U

@[simp] theorem mem_supportSurface {m lo hi y : Nat} {T : BinaryTree Nat} {w : Fin m→Nat}
    {U : Finset Nat} {t : Fin (m+1)} :
    y∈supportSurface U T w t lo hi ↔ OnSurface y (clip lo hi (splaySeq T w t)) ∧ y∈U := by simp [supportSurface]

@[simp] theorem mem_supportBad {m lo hi y : Nat} {T : BinaryTree Nat} {w : Fin m→Nat}
    {U : Finset Nat} {t : Fin (m+1)} :
    y∈supportBad U T w t lo hi ↔ y∈supportSurface U T w t lo hi ∧ ¬markedAt T w t lo hi y := by
  simp [supportBad, and_assoc, and_comm]

theorem support_shrink {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (bounds : lo≤hi) (i : Fin m) (out : w i<lo ∨ hi<w i) (U : Finset Nat) :
    supportSurface U T w i.succ lo hi⊆supportSurface U T w i.castSucc lo hi := by
  intro y ym
  obtain ⟨next,mem⟩:=mem_supportSurface.mp ym
  rw [splaySeq_succ] at next
  exact mem_supportSurface.mpr ⟨surface_splay _ (seq_bst bst _ _) (seq_member (has i) _ _) out bounds next,mem⟩

theorem support_bad_growth {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (bounds : lo≤hi) (i : Fin m) (out : w i<lo ∨ hi<w i) (U : Finset Nat) (f : Nat→Nat) (c : Nat) :
    (fiber f c (supportBad U T w i.succ lo hi)).card ≤
      (fiber f c (supportBad U T w i.castSucc lo hi)).card+(fiber f c (endpointSet (rowHits T w i lo hi))).card := by
  classical
  let xs:=rowHits T w i lo hi
  let B1:=supportBad U T w i.succ lo hi
  let B0:=supportBad U T w i.castSucc lo hi
  have sub:fiber f c B1⊆(fiber f c B0)∪fiber f c (endpointSet xs) := by
    intro y m1
    obtain ⟨bad,eq⟩:=mem_fiber.mp m1
    obtain ⟨s1,no⟩:=mem_supportBad.mp bad
    have s0:=support_shrink w bst has bounds i out U s1
    have s:=(mem_supportSurface.mp s1).1
    rw [splaySeq_succ] at s
    by_cases h:y∈xs
    · apply Finset.mem_union_right; apply mem_fiber.mpr
      exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h,
        unmarked_survivor (seq_bst bst _ _) (seq_member (has i) _ _) out bounds h s
          (fun a=>no (now_mark w bst has out a))⟩,eq⟩
    · apply Finset.mem_union_left; apply mem_fiber.mpr
      refine ⟨mem_supportBad.mpr ⟨s0,?_⟩,eq⟩
      intro old
      apply no (carry_mark w bst has old _)
      intro hit
      have region:y∈(clip lo hi (splay (splaySeq T w i.castSucc) (w i))).inorder :=
        s.elim (fun a=>(spine_members _).2 _ a) (fun a=>(spine_members _).1 _ a)
      exact h (List.mem_filter.mpr ⟨hit,by simpa [inRange] using clip_range lo hi _ y region⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

private theorem colored_keys (xs : Slice) (f : Nat→Nat) (c : Nat) :
    (colored (pcolor f) c xs).map Prod.fst=colored f c (xs.map Prod.fst) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>by_cases eq:f a.1=c <;> simp [colored,pcolor,eq,ih] at *

theorem cell_size (m : Matching) (f : Nat→Nat) (c : Nat) (uniq : (contacts m).Nodup)
    (X : Finset Nat) (all : ∀y∈contacts m,y∈X) : (cell f m c).length≤(fiber f c X).card := by
  let v:= (cell f m c).map Prod.fst
  have eq:v=colored f c (contacts m) := (colored_keys _ _ _).trans (by rw [tape_keys])
  have nd:v.Nodup := eq ▸ uniq.filter _
  have sub:v.toFinset⊆fiber f c X := by
    intro a h
    have k:=List.mem_toFinset.mp h
    rw [eq] at k
    exact mem_fiber.mpr ⟨all _ (mem_colored.mp k).1,(mem_colored.mp k).2⟩
  have bound:=Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd] at bound
  simpa [v] using bound

theorem retained_count (xs : Slice) :
    (xs.filter (fun a=>a.2!=.lose)).length=winCount xs+singleCount xs := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>rcases a with ⟨k,r⟩; cases r <;> simp [winCount,singleCount,BEq.beq] at * <;> omega

theorem cell_survivors {lo hi x : Nat} {t : BinaryTree Nat} (bst : t.IsBST) (has : x∈t) (bounds : lo≤hi)
    (out : x<lo ∨ hi<x) (f : Nat→Nat) (mono : Monotone f) (q : Matching) (U : Finset Nat)
    (labels : tape q=frameTape lo hi (descend t x).2) (names : contacts q=hitsIn lo hi t x)
    {c : Nat} (active : c∈colors f (contacts q)) (inner : c∉(endpointSet (hitsIn lo hi t x)).image f) :
    (fiber f c (surfaceSet (clip lo hi (splay t x))∩U)).card≤winCount (cell f q c)+singleCount (cell f q c) := by
  let keep:=(cell f q c).filter (fun a=>a.2!=.lose)
  have sub:fiber f c (surfaceSet (clip lo hi (splay t x))∩U)⊆(keep.map Prod.fst).toFinset := by
    intro y hy
    obtain ⟨inPost,fc⟩:=mem_fiber.mp hy
    have post:=mem_surface.mp (Finset.mem_inter.mp inPost).1
    have mid:=outside_edges_middle mono (names ▸ active) inner fc
    have seen:=full_middle bst bounds out (surface_splay _ bst has out bounds post) mid
    have origin:y∈(tape q).map Prod.fst:=by rw [tape_keys,names]; exact seen
    obtain ⟨⟨k,r⟩,mem,eq⟩:=List.mem_map.mp origin
    change k=y at eq
    subst k
    have good:r≠.lose := by rintro rfl; exact lost_middle bst has out bounds mid (labels ▸ mem) post
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨(y,r),List.mem_filter.mpr ⟨mem_colored.mpr ⟨mem,fc⟩,by simpa using good⟩,rfl⟩
  have h:=(Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simpa [keep,retained_count] using h

end SplayTraversal.Fringe
