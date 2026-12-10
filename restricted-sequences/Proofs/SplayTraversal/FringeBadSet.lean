import SplayTraversal.FringeLosers

/-! Concrete bad-key receipts on any arbitrary virgin subinterval of the
original search permutation, including arbitrary previous history. -/
namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

def surfaceSet (t : Tree) : Finset Nat := (rightSpine t++leftSpine t).toFinset

@[simp] theorem mem_surface {t : Tree} {y : Nat} : y∈surfaceSet t ↔ OnSurface y t := by
  simp [surfaceSet,OnSurface]

def markedAt {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (t : Fin (m+1)) (lo hi y : Nat) : Prop :=
  ∃u : Fin m,u.val < t.val ∧ (w u<lo ∨ hi<w u) ∧ Nonempty (Covered (splaySeq T w t) y (w u))

@[simp] theorem marked_cast {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) (lo hi y : Nat) :
    markedAt T w i.castSucc lo hi y ↔ Marked T w i lo hi y := Iff.rfl

noncomputable def badSet {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (t : Fin (m+1)) (lo hi : Nat) :
    Finset Nat := by classical exact (surfaceSet (clip lo hi (splaySeq T w t))).filter (fun y=>¬markedAt T w t lo hi y)

@[simp] theorem mem_bad {m lo hi y : Nat} {T : BinaryTree Nat} {w : Fin m→Nat} {t : Fin (m+1)} :
    y∈badSet T w t lo hi ↔ OnSurface y (clip lo hi (splaySeq T w t)) ∧ ¬markedAt T w t lo hi y := by
  classical simp [badSet]

theorem carry_mark {m : Nat} {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST) (has : ∀i,w i∈T)
    {i : Fin m} {lo hi y : Nat} (old : markedAt T w i.castSucc lo hi y) (miss : y∉visited (splaySeq T w i.castSucc) (w i)) :
    markedAt T w i.succ lo hi y := by
  obtain ⟨u,ui,out,⟨c⟩⟩:=old
  refine ⟨u,lt_trans ui (Nat.lt_succ_self _),out,preserve_cover w bst has i.castSucc i.succ (by exact Nat.le_succ _) c ?_⟩
  intro j ji ij
  change i.val ≤ j.val at ji
  change j.val < i.val+1 at ij
  obtain rfl:i=j:=Fin.ext (by omega)
  exact miss

theorem now_mark {m : Nat} {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST) (has : ∀i,w i∈T)
    {i : Fin m} {lo hi y : Nat} (out : w i<lo ∨ hi<w i)
    (fresh : NewlyMarked (descend (splaySeq T w i.castSucc) (w i)).2 y) : markedAt T w i.succ lo hi y := by
  obtain ⟨d,h⟩:=fresh
  refine ⟨i,Nat.lt_succ_self _,out,?_⟩
  rw [splaySeq_succ]
  exact fresh_cover (seq_bst bst _ _) (seq_member (has i) _ _) d h

def rowHits {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) (lo hi : Nat) :=
  hitsIn lo hi (splaySeq T w i.castSucc) (w i)

def positive {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) (lo hi : Nat) :=
  if rowHits T w i lo hi=[] then 0 else 1

noncomputable def endpointSet (xs : List Nat) : Finset Nat := by classical exact xs.toFinset.filter (fun y=>Extreme y xs)

theorem endpoints_le (xs : List Nat) : (endpointSet xs).card ≤ (if xs=[] then 0 else 2) := by
  classical
  by_cases empty:xs=[]
  · simp [empty,endpointSet]
  · rw [ite_eq_right empty]
    exact extreme_count _ xs (by intro y h; exact List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      (by intro y h; exact (Finset.mem_filter.mp h).2)

theorem bad_step {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (bounds : lo≤hi) (i : Fin m) (out : w i<lo ∨ hi<w i) :
    (badSet T w i.castSucc lo hi ∩ (rowHits T w i lo hi).toFinset).card+(badSet T w i.succ lo hi).card ≤
      (badSet T w i.castSucc lo hi).card+2*positive T w i lo hi := by
  classical
  let xs:=rowHits T w i lo hi
  let b0:=badSet T w i.castSucc lo hi
  let b1:=badSet T w i.succ lo hi
  have subset:b1⊆(b0\xs.toFinset)∪endpointSet xs := by
    intro y post
    obtain ⟨surface,nomark⟩:=mem_bad.mp post
    rw [splaySeq_succ] at surface
    by_cases touched:y∈xs
    · apply Finset.mem_union_right
      have extreme:=unmarked_survivor (seq_bst bst _ _) (seq_member (has i) _ _) out bounds touched surface
        (fun f=>nomark (now_mark w bst has out f))
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr touched,extreme⟩
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨mem_bad.mpr ⟨surface_splay _ (seq_bst bst _ _) (seq_member (has i) _ _) out bounds surface,?_⟩,
        fun z=>touched (List.mem_toFinset.mp z)⟩
      intro prev
      apply nomark (carry_mark w bst has prev _)
      intro visit
      have inode:y∈(clip lo hi (splay (splaySeq T w i.castSucc) (w i))).inorder :=
        surface.elim (fun h=>(spine_members _).2 _ h) (fun h=>(spine_members _).1 _ h)
      exact touched (List.mem_filter.mpr ⟨visit,by simpa [inRange] using clip_range lo hi _ y inode⟩)
  have after:=(Finset.card_le_card subset).trans (Finset.card_union_le ..)
  have before:=Finset.card_sdiff_add_card_inter b0 xs.toFinset
  have ext:=endpoints_le xs
  change (b0∩xs.toFinset).card+b1.card≤b0.card+2*(if xs=[] then 0 else 1)
  have same : (if xs=[] then 0 else 2)=2*(if xs=[] then 0 else 1) := by split <;> rfl
  rw [←same]
  omega

#print axioms bad_step
end SplayTraversal.Fringe
