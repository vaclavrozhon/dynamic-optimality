import SplayTraversal.LossWinner
import SplayTraversal.LossClock
import SplayTraversal.WeakHistory
import SplayTraversal.ActualComponents

/-! Geometric first-return certificates for ordinary successful, possibly
repeated searches. Equal earlier donor names need not have equal dates. -/
namespace SplayTraversal.Physical.Weak
open BinaryTree SplayTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable

structure Run (m:Nat) where
  initial : BinaryTree Nat
  word : Fin m → Nat
  bst : initial.IsBST
  present : ∀i,word i∈initial

namespace Run
variable {m:Nat} (E:Run m)

def state (i:Fin m) := splaySeq E.initial E.word i.castSucc
def seen (i:Fin m) (y:Nat) : Prop := y∈visited (E.state i) (E.word i)
def lost (i:Fin m) (y:Nat) : Prop := y∈Date.losses (descend (E.state i) (E.word i)).2
def wall (i j:Fin m) : Prop :=
  E.word i ≠ E.word j ∧ ∀k:Fin m,k < j →
    ¬(min (E.word i) (E.word j) < E.word k ∧ E.word k < max (E.word i) (E.word j))

structure Contact (i j:Fin m) (y:Nat) : Prop where
  lt : i < j
  first : E.seen i y
  second : E.seen j y
  missed : ∀k:Fin m,i < k → k < j → ¬E.seen k y

variable {E}

theorem Contact.holds {i j:Fin m} {y:Nat} (c:E.Contact i j y)
    {l r:BinaryTree Nat} (sub:WholeSubtree (.node y l r) (splay (E.state i) (E.word i)))
    (s:Fin (m+1)) (lower:i.succ ≤ s) (upper:s ≤ j.castSucc) :
    WholeSubtree (.node y l r) (splaySeq E.initial E.word s) :=by
  induction s using Fin.induction with
  | zero => have bad:i.val+1 ≤ 0:=lower;omega
  | succ k ih =>
    rcases lower.eq_or_lt with eq|lt
    · have ik : i=k := Fin.succ_injective _ eq
      subst k
      rwa [splaySeq_succ]
    · have prev:i.succ ≤ k.castSucc:=show i.val+1 ≤ k.val from Nat.le_of_lt_succ lt
      have old:=ih prev ((show k.castSucc ≤ k.succ from Nat.le_succ _).trans upper)
      have miss:=c.missed k (show i < k from prev) (show k < j from upper)
      rw [splaySeq_succ]
      exact ordinary_frozen (seq_bst E.bst _ _) (seq_member (E.present k) _ _) old
        (fun inside=>miss ((hit_root_iff (seq_bst E.bst _ _) (seq_member (E.present k) _ _) old).2 inside))

theorem Contact.no_other {i j k:Fin m} {y z:Nat} (c:E.Contact i j y)
    {l r:BinaryTree Nat} (sub:WholeSubtree (.node y l r) (splay (E.state i) (E.word i)))
    (ik:i < k) (kj:k < j) (inside:z∈(.node y l r:BinaryTree Nat)) : ¬E.seen k z :=by
  have old:=c.holds sub k.castSucc ik kj.le
  have miss:=c.missed k ik kj
  exact missed_keys (seq_bst E.bst _ _) (seq_member (E.present k) _ _) old
    (fun inner=>miss ((hit_root_iff (seq_bst E.bst _ _) (seq_member (E.present k) _ _) old).2 inner)) inside

theorem seen_member {i k:Fin m} {z:Nat} (h:E.seen k z) : z∈E.state i:=by
  have mem:=mem_iff_mem_toKeyList.1 (visited_mem h)
  change z∈(splaySeq _ _ _).toKeyList at mem
  rw [seq_keys] at mem
  exact seq_member (mem_iff_mem_toKeyList.2 mem) _ _

theorem Contact.different_source {i j:Fin m} {y:Nat} (c:E.Contact i j y)
    (fresh:y≠E.word i) : E.word i≠E.word j := by
  obtain ⟨l,r,top⟩:=splay_root_of_contains' (E.state i) (E.word i)
    (seq_bst E.bst _ _) (seq_member (E.present i) _ _)
  obtain ⟨a,b,sub⟩:=exists_original_branch
    (seq_member (t:=E.initial) (x:=y) (mem_iff_mem_toKeyList.2 (by
      have h:=mem_iff_mem_toKeyList.1 (visited_mem c.first)
      change y∈(splaySeq _ _ _).toKeyList at h
      rwa [seq_keys] at h)) E.word i.succ)
  rw [splaySeq_succ] at sub
  have old:=c.holds sub j.castSucc c.lt le_rfl
  have inside: E.word j∈(.node y a b:BinaryTree Nat):=
    (hit_root_iff (seq_bst E.bst _ _) (seq_member (E.present j) _ _) old).1 c.second
  intro eq
  rw [←eq] at inside
  change WholeSubtree _ (splay (E.state i) (E.word i)) at sub
  rw [top] at sub
  have bst:(.node (E.word i) l r:BinaryTree Nat).IsBST:=top ▸ IsBST_splay _ _ (seq_bst E.bst _ _)
  have impossible:= (hit_root_iff bst (Mem.here:E.word i∈(.node (E.word i) l r:BinaryTree Nat)) sub).2 inside
  simp [visited,fresh] at impossible

theorem Contact.winner_wall {i j:Fin m} {y:Nat} (c:E.Contact i j y)
    (av:Avoid231 E.word) (active:InComponent E.word j y) (fresh:y≠E.word i) (won:¬E.lost i y) :
    E.wall i j :=by
  have diff:=c.different_source fresh
  refine ⟨diff,?_⟩
  obtain ⟨l,r,sub,left,right⟩:=Transfer.winner_interval (seq_bst E.bst _ _)
    (seq_member (E.present i) _ _) c.first fresh won
  intro k kj between
  have isSeen : E.seen k (E.word k):=by
    change E.word k∈visited (splaySeq E.initial E.word k.castSucc) (E.word k)
    rw [visited_native (seq_bst E.bst _ _) (seq_member (E.present k) _ _)]
    simp
  rcases lt_or_gt_of_ne diff with lo|hi
  · rw [min_eq_left lo.le,max_eq_right lo.le] at between
    rcases lt_trichotomy k i with ki|rfl|ik
    · exact upper_block E.word E.bst E.present av ki between.1 (active.1 k kj between.2) c.first
    · exact (lt_irrefl _) between.1
    · exact c.no_other sub ik kj
        (left _ (seq_member (E.present k) _ _) between.1 (active.1 k kj between.2).le) isSeen
  · rw [min_eq_right hi.le,max_eq_left hi.le] at between
    rcases lt_trichotomy k i with ki|rfl|ik
    · exact av k i j ki c.lt between.1 between.2
    · exact (lt_irrefl _) between.2
    · exact c.no_other sub ik kj
        (right _ (seq_member (E.present k) _ _) (active.2 k kj between.1).le between.2) isSeen

/-- Two equal-source, same-side pending winner intervals cannot close in
the same order when the earlier batch is still pending at the later birth. -/
theorem Contact.batch_nesting {g i j l:Fin m} {a b:Nat}
    (A:E.Contact g j a) (B:E.Contact i l b)
    (gwon:¬E.lost g a) (iwon:¬E.lost i b)
    (value:E.word g=E.word i) (same:(E.word g < a ∧ E.word i < b) ∨ (a < E.word g ∧ b < E.word i))
    (gi:g < i) (ij:i < j) (jl:j < l) : False :=by
  have ga:a≠E.word g:=by rcases same with s|s <;> omega
  have ib:b≠E.word i:=by rcases same with s|s <;> omega
  obtain ⟨al,ar,old,aleft,aright⟩:=Transfer.winner_interval (seq_bst E.bst _ _)
    (seq_member (E.present g) _ _) A.first ga gwon
  obtain ⟨bl,br,new,bleft,bright⟩:=Transfer.winner_interval (seq_bst E.bst _ _)
    (seq_member (E.present i) _ _) B.first ib iwon
  rcases same with s|s
  · rcases le_or_gt b a with ba|ab
    · exact A.no_other old gi ij (aleft b (seen_member B.first) (value ▸ s.2) ba) B.first
    · exact B.no_other new ij jl (bleft a (seen_member A.first) (value ▸ s.1) ab.le) A.second
  · rcases le_or_gt a b with ab|ba
    · exact A.no_other old gi ij (aright b (seen_member B.first) ab (value ▸ s.2)) B.first
    · exact B.no_other new ij jl (bright a (seen_member A.first) ba.le (value ▸ s.1)) A.second

end Run
end
end SplayTraversal.Physical.Weak
#print axioms SplayTraversal.Physical.Weak.Run.Contact.batch_nesting
#print axioms SplayTraversal.Physical.Weak.Run.Contact.winner_wall
