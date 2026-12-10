import SplayLaminar.SparseTailCuts
import SplayLaminar.SparseAtomInvoice

namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

def Internal (c : Nat) (i : Fin E.dates) := (E.liveNames c i).Nonempty → E.atom (E.word i)=c

theorem tail_source {c l h : Nat} {i k : Fin E.dates} (span : E.Span c l h) (last : E.atom (E.word k)=c)
    (before : i≤k) : E.atom (E.word i)=c ↔ E.tailLo c (E.word k) l i.val≤E.word i ∧
    E.word i≤E.tailHi c (E.word k) h i.val := by
  rw [←E.tail_live span last before (E.present i)]
  exact ⟨fun col=>⟨col,i,le_rfl,E.own_source i⟩,And.left⟩

theorem tail_min_iff {c l h : Nat} {i k : Fin E.dates} (span : E.Span c l h) (last : E.atom (E.word k)=c)
    (before : i<k) : E.atom (E.word i)=c ∧ E.word i<E.word k ↔
      E.tailLo c (E.word k) l i.val≤E.word i ∧ E.word i≤E.word k := by
  have eq:=E.tail_source span last before.le
  have center:=E.center_live span last before.le
  have ne:=E.skeleton.word_injective.ne before.ne
  constructor
  · rintro ⟨a,b⟩;exact ⟨(eq.1 a).1,b.le⟩
  · rintro ⟨a,b⟩;exact ⟨eq.2 ⟨a,b.trans center.2⟩,lt_of_le_of_ne b ne⟩

theorem tail_max_iff {c l h : Nat} {i k : Fin E.dates} (span : E.Span c l h) (last : E.atom (E.word k)=c)
    (before : i<k) : E.atom (E.word i)=c ∧ E.word k<E.word i ↔
      E.word k≤E.word i ∧ E.word i≤E.tailHi c (E.word k) h i.val := by
  have eq:=E.tail_source span last before.le
  have center:=E.center_live span last before.le
  have ne:=E.skeleton.word_injective.ne before.ne
  constructor
  · rintro ⟨a,b⟩;exact ⟨b.le,(eq.1 a).2⟩
  · rintro ⟨a,b⟩;exact ⟨eq.2 ⟨center.1.trans a,b⟩,lt_of_le_of_ne a ne.symm⟩

theorem tail_min_idle {c l h : Nat} {i k : Fin E.dates} (span : E.Span c l h) (last : E.atom (E.word k)=c)
    (before : i<k) (internal : E.Internal c i) (small : E.word i<E.tailLo c (E.word k) l i.val) :
    rowHits E.initial E.word i (E.tailLo c (E.word k) l i.val) (E.word k)=[] := by
  apply List.eq_nil_iff_forall_not_mem.2; intro y hit
  obtain ⟨raw,a,_⟩:=(E.lower_hits span last before.le).1 hit
  exact small.not_ge ((E.tail_source span last before.le).1 (internal ⟨y,E.mem_live.2 ⟨raw,a⟩⟩)).1

theorem tail_max_idle {c l h : Nat} {i k : Fin E.dates} (span : E.Span c l h) (last : E.atom (E.word k)=c)
    (before : i<k) (internal : E.Internal c i) (above : E.tailHi c (E.word k) h i.val<E.word i) :
    rowHits E.initial E.word i (E.word k) (E.tailHi c (E.word k) h i.val)=[] := by
  apply List.eq_nil_iff_forall_not_mem.2; intro y hit
  obtain ⟨raw,a,_⟩:=(E.upper_hits span last before.le).1 hit
  exact above.not_ge ((E.tail_source span last before.le).1 (internal ⟨y,E.mem_live.2 ⟨raw,a⟩⟩)).2

theorem tail_bases (c z l h t : Nat) : l≤E.tailLo c z l t ∧ E.tailHi c z h t≤h := by
  induction t with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ t ih =>
    change l ≤ (if _ then max (E.tailLo c z l t) _ else _) ∧ (if _ then min (E.tailHi c z h t) _ else _)≤h
    constructor
    · split;exact ih.1.trans (le_max_left ..);exact ih.1
    · split;exact (min_le_left ..).trans ih.2;exact ih.2

#print axioms tail_min_iff
#print axioms tail_max_idle
end
end SplayLaminar.Preorder.PartialExecution
