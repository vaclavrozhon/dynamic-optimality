import SplayLaminar.SparseAtomFlow
import SplayLaminar.SparseFarSpan

/-! Actual rising and falling rank endpoints, valid for unqueried passive
members in the ambient initial dictionary. The witnesses are literal
visits on this dictionary, not visits in a prepared tree. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

def Span (c l h : Nat) := l≤h ∧ ∀x∈E.initial,E.atom x=c ↔ l≤x ∧ x≤h
def Above (c : Nat) (u : Fin E.dates) := c<E.atom (E.word u) ∧
  ∃y,E.Alive c u.val y ∧ y∈E.skeleton.sparseHits E.initial u
def Below (c : Nat) (u : Fin E.dates) := E.atom (E.word u)<c ∧
  ∃y,E.Alive c u.val y ∧ y∈E.skeleton.sparseHits E.initial u

def rise (c l t : Nat) : Nat := Nat.rec l (fun j prev=>
  if E.atom (E.skeleton.row j).key=c then max prev ((E.skeleton.row j).key+1) else prev) t
def fall (c h t : Nat) : Nat := Nat.rec h (fun j prev=>
  if E.atom (E.skeleton.row j).key=c then min prev ((E.skeleton.row j).key-1) else prev) t

theorem next_right {c : Nat} {s u : Fin E.dates} (endpt : E.Above c u)
    (own : E.atom (E.word s)=c) (clock : s≤u) :
    (∃z,z∈(E.skeleton.row s.val).right) ∧ ∀z,z∉(E.skeleton.row s.val).left := by
  obtain ⟨side,y,live,hit⟩:=endpt
  have su:=lt_of_le_of_ne clock (fun eq=>side.ne (eq ▸ own.symm))
  subst c;exact E.positive_forces_right su live hit side

theorem next_left {c : Nat} {s u : Fin E.dates} (endpt : E.Below c u)
    (own : E.atom (E.word s)=c) (clock : s≤u) :
    (∃z,z∈(E.skeleton.row s.val).left) ∧ ∀z,z∉(E.skeleton.row s.val).right := by
  obtain ⟨side,y,live,hit⟩:=endpt
  have su:=lt_of_le_of_ne clock (fun eq=>side.ne (eq ▸ own))
  subst c;exact E.positive_forces_left su live hit side

theorem rising_live {c l h t x : Nat} {u : Fin E.dates} (span : E.Span c l h) (endpt : E.Above c u)
    (clock : t≤u.val+1) (mem : x∈E.initial) : E.Alive c t x ↔ E.rise c l t≤x ∧ x≤h := by
  induction t with
  | zero => exact (E.alive_zero (Nat.zero_lt_of_lt u.isLt)).trans (span.2 _ mem)
  | succ t ih =>
    have tu : t≤u.val:=by omega
    let s : Fin E.dates:=⟨t,tu.trans_lt u.isLt⟩
    have prev := ih (by omega)
    by_cases own : E.atom (E.word s)=c
    · obtain ⟨right,left⟩:=E.next_right endpt own tu
      have next:=E.after_min (y:=x) right left
      rw [own] at next
      change E.Alive c (t+1) x ↔ (if E.atom (E.word s)=c then max (E.rise c l t) (E.word s+1) else _)≤x ∧ x≤h
      rw [ite_eq_left own,next,prev]; omega
    · change E.Alive c (t+1) x ↔ (if E.atom (E.word s)=c then max (E.rise c l t) (E.word s+1) else _)≤x ∧ x≤h
      rw [ite_eq_right own,E.other_unchanged own,prev]; rfl

theorem falling_live {c l h t x : Nat} {u : Fin E.dates} (span : E.Span c l h) (endpt : E.Below c u)
    (clock : t≤u.val+1) (mem : x∈E.initial) : E.Alive c t x ↔ l≤x ∧ x≤E.fall c h t := by
  induction t with
  | zero => exact (E.alive_zero (Nat.zero_lt_of_lt u.isLt)).trans (span.2 _ mem)
  | succ t ih =>
    have tu : t≤u.val:=by omega
    let s : Fin E.dates:=⟨t,tu.trans_lt u.isLt⟩
    have prev:=ih (by omega)
    by_cases own : E.atom (E.word s)=c
    · obtain ⟨left,right⟩:=E.next_left endpt own tu
      obtain ⟨z,zm⟩:=left
      have zm':z∈(E.skeleton.row s.val).tree:=mem_node_iff.2 (.inr (.inl zm))
      have pos : z<E.word s:=((E.skeleton.source_side s.isLt zm').1).2 zm
      have next:=E.after_max (y:=x) ⟨z,zm⟩ right
      rw [own] at next
      change E.Alive c (t+1) x ↔ l≤x ∧ x≤(if E.atom (E.word s)=c then min (E.fall c h t) (E.word s-1) else _)
      rw [ite_eq_left own,next,prev]; omega
    · change E.Alive c (t+1) x ↔ l≤x ∧ x≤(if E.atom (E.word s)=c then min (E.fall c h t) (E.word s-1) else _)
      rw [ite_eq_right own,E.other_unchanged own,prev]; rfl

theorem on_initial {i : Fin E.dates} {y : Nat} (hit : y∈E.skeleton.sparseHits E.initial i) : y∈E.initial := by
  have hi:=mem_iff_mem_toKeyList.1 (visited_mem hit)
  rw [seq_keys] at hi
  exact mem_iff_mem_toKeyList.2 hi

theorem rising_hit {c l h y : Nat} {u i : Fin E.dates} (span : E.Span c l h)
    (endpt : E.Above c u) (clock : i≤u) :
    y∈rowHits E.initial E.word i (E.rise c l i.val) h ↔
      y∈E.skeleton.sparseHits E.initial i ∧ E.Alive c i.val y := by
  rw [E.rowHits_iff]
  exact and_congr_right (fun hit=>(E.rising_live span endpt (Nat.le_succ_of_le clock) (E.on_initial hit)).symm)

theorem falling_hit {c l h y : Nat} {u i : Fin E.dates} (span : E.Span c l h)
    (endpt : E.Below c u) (clock : i≤u) :
    y∈rowHits E.initial E.word i l (E.fall c h i.val) ↔
      y∈E.skeleton.sparseHits E.initial i ∧ E.Alive c i.val y := by
  rw [E.rowHits_iff]
  exact and_congr_right (fun hit=>(E.falling_live span endpt (Nat.le_succ_of_le clock) (E.on_initial hit)).symm)

#print axioms rising_hit
#print axioms falling_hit
end
end SplayLaminar.Preorder.PartialExecution
