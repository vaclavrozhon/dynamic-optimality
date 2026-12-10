import SplayTraversal.SupportedExterior

/-! Lower retirements for an arbitrary weak 231 word, including repeated
sources. A positive nonterminal row transfers its prefix to the next
*different* source. Repeated searches at a root cost no frames. -/
namespace SplayTraversal.Physical.Weak
open SplayTree BinaryTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {m:Nat}

theorem past_lower_le {w:Fin m→Nat} (av:Avoid231 w) {u i:Fin m}
    (ui:u < i) (low:w u < w i) : w u ≤ floorKey w i := by
  obtain ⟨j,ij,fl⟩:=floor_attained w i
  rw [←fl]
  rcases ij.eq_or_lt with eq|lt
  · rw [←eq];exact low.le
  · exact le_of_not_gt (fun bad=>av _ _ _ ui lt bad low)

def changes (w:Fin m→Nat) (i:Fin m) := univ.filter (fun j=>i < j ∧ w j≠w i)

private theorem has_change {w:Fin m→Nat} {i:Fin m} (open_:¬Closed w i) : (changes w i).Nonempty := by
  unfold Closed at open_
  push Not at open_
  obtain ⟨j,ij,lt⟩:=open_
  exact ⟨j,mem_filter.2 ⟨mem_univ _,ij,lt.ne⟩⟩

def nextDiff (w:Fin m→Nat) (i:Fin m) := if h:(changes w i).Nonempty then (changes w i).min' h else i

theorem next_spec {w:Fin m→Nat} (av:Avoid231 w) {i:Fin m} (open_:¬Closed w i) :
    i < nextDiff w i ∧ w (nextDiff w i) < w i ∧ ∀u,i < u→u < nextDiff w i→w u=w i := by
  have nc:=has_change open_
  let j:=(changes w i).min' nc
  have mem:j∈changes w i:=min'_mem _ _
  have ⟨ij,ne⟩:=(mem_filter.1 mem).2
  have eq:nextDiff w i=j:=by simp [nextDiff,nc,j]
  rw [eq]
  refine ⟨ij,?_,?_⟩
  · unfold Closed at open_
    push Not at open_
    obtain ⟨u,iu,small⟩:=open_
    have ju:j ≤ u:=min'_le _ u (mem_filter.2 ⟨mem_univ _,iu,small.ne⟩)
    rcases ju.eq_or_lt with id|order
    · exact id ▸ small
    · exact lt_of_le_of_ne (le_of_not_gt (av i j u ij order small)) ne
  · intro u iu uj
    by_contra d
    exact uj.not_ge (min'_le _ u (mem_filter.2 ⟨mem_univ _,iu,d⟩))

theorem root_run {t:BinaryTree Nat} {w:Fin m→Nat} (bst:t.IsBST) (has:∀i,w i∈t)
    {i j:Fin m} (ij:i < j) (same:∀k,i < k→k < j→w k=w i) :
    splaySeq t w j.castSucc=splay (splaySeq t w i.castSucc) (w i) := by
  let T:=splaySeq t w
  obtain ⟨l,r,root⟩:=splay_root_of_contains' (T i.castSucc) (w i) (seq_bst bst _ _) (seq_member (has i) _ _)
  have after:T i.succ=.node (w i) l r:=(splaySeq_succ ..).trans root
  have holds (s:Fin (m+1)) (lo:i.succ ≤ s) (hi:s ≤ j.castSucc) : T s=.node (w i) l r := by
    induction s using Fin.induction with
    | zero => have bad:i.val+1 ≤ 0:=lo;omega
    | succ k ih =>
      rcases lo.eq_or_lt with id|lt
      · exact id ▸ after
      · have prev:i.succ ≤ k.castSucc:=show i.val+1 ≤ k.val from Nat.le_of_lt_succ lt
        have old:=ih prev ((show k.castSucc ≤ k.succ from Nat.le_succ _).trans hi)
        change splaySeq t w k.succ=_
        rw [splaySeq_succ,show splaySeq t w k.castSucc=_ from old,same k prev hi]
        simp [splay,descend_node_eq,splayUp]
  exact (holds j.castSucc ij le_rfl).trans root.symm

theorem nonzero_next_injective {t:BinaryTree Nat} (w:Fin m→Nat) (bst:t.IsBST) (has:∀i,w i∈t)
    (av:Avoid231 w) {i k:Fin m} (io:¬Closed w i) (ko:¬Closed w k)
    (iv:0 < (spineWinners (splaySeq t w i.castSucc) (w i) (floorKey w i)).length)
    (kv:0 < (spineWinners (splaySeq t w k.castSucc) (w k) (floorKey w k)).length)
    (eq:nextDiff w i=nextDiff w k) : i=k := by
  have ordered {u v:Fin m} (uv:u < v) (uo:¬Closed w u) (vo:¬Closed w v)
      (nz:0 < (spineWinners (splaySeq t w v.castSucc) (w v) (floorKey w v)).length)
      (same:nextDiff w u=nextDiff w v) : False := by
    have a:=next_spec av uo
    have b:=next_spec av vo
    have stop:v < nextDiff w u:=same ▸ b.1
    have r:=root_run bst has uv (fun z uz zv=>a.2.2 z uz (zv.trans stop))
    obtain ⟨l,p,top⟩:=splay_root_of_contains' (splaySeq t w u.castSucc) (w u) (seq_bst bst _ _) (seq_member (has u) _ _)
    rw [r,top,a.2.2 v uv stop] at nz
    simp [spineWinners,descend_node_eq,groups,lowWinners] at nz
  rcases lt_trichotomy i k with lt|e|gt
  · exact (ordered lt io ko kv eq).elim
  · exact e
  · exact (ordered gt ko io iv eq.symm).elim

end
end SplayTraversal.Physical.Weak
#print axioms SplayTraversal.Physical.Weak.nonzero_next_injective
