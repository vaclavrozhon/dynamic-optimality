import SplayLaminar.SparseAtomInvoice
import SplayLaminar.SparseArmBlock

/-! Exact geometry and physical matching on a proper one-sided phase,
where a real later foreign search visits this atom. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
open DequeSplay DequeSplay.Relaxed DequeSplay.StaticPath
noncomputable section
variable (E : PartialExecution)

theorem rising_own {c l h : Nat} {u i : Fin E.dates} (span : E.Span c l h) (endpt : E.Above c u)
    (clock : i≤u) : E.atom (E.word i)=c ↔ E.rise c l i.val≤E.word i ∧ E.word i≤h := by
  rw [←E.rising_live span endpt (Nat.le_succ_of_le clock) (E.present i)]
  exact ⟨fun col=>⟨col,i,le_rfl,E.own_source i⟩,And.left⟩

theorem falling_own {c l h : Nat} {u i : Fin E.dates} (span : E.Span c l h) (endpt : E.Below c u)
    (clock : i≤u) : E.atom (E.word i)=c ↔ l≤E.word i ∧ E.word i≤E.fall c h i.val := by
  rw [←E.falling_live span endpt (Nat.le_succ_of_le clock) (E.present i)]
  exact ⟨fun col=>⟨col,i,le_rfl,E.own_source i⟩,And.left⟩

theorem rising_base (c l t : Nat) : l≤E.rise c l t := by
  induction t with
  | zero => rfl
  | succ t ih => change _ ≤ if _ then max (E.rise c l t) _ else _;split;exact ih.trans (le_max_left ..);exact ih

theorem falling_top (c h t : Nat) : E.fall c h t≤h := by
  induction t with
  | zero => rfl
  | succ t ih => change (if _ then min (E.fall c h t) _ else _)≤_;split;exact (min_le_left ..).trans ih;exact ih

theorem rising_idle {c l h : Nat} {s u i : Fin E.dates} (span : E.Span c l h) (endpt : E.Above c u)
    (start : E.atom (E.word s)=c) (early : s ≤ i) (clock : i≤u) (below : E.word i<E.rise c l i.val) :
    rowHits E.initial E.word i (E.rise c l i.val) h=[] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro y hit
  obtain ⟨visit,live⟩:=(E.rising_hit span endpt clock).1 hit
  have lower:=((E.rising_live span endpt (Nat.le_succ_of_le clock) (E.on_initial visit)).1 live).1
  have notOwn : E.atom (E.word i)≠c:=fun own=>below.not_ge ((E.rising_own span endpt clock).1 own).1
  have si : s < i:=lt_of_le_of_ne early (fun eq=>notOwn (eq ▸ start))
  obtain ⟨side,q,al,raw⟩:=endpt
  subst c
  have ownerSide:=(E.foreign_order (si.trans_le clock) si al live raw visit).1 side
  exact notOwn (le_antisymm ((color_mono _ (below.le.trans lower)).trans_eq live.1) ownerSide)

theorem falling_idle {c l h : Nat} {s u i : Fin E.dates} (span : E.Span c l h) (endpt : E.Below c u)
    (start : E.atom (E.word s)=c) (early : s ≤ i) (clock : i≤u) (above : E.fall c h i.val<E.word i) :
    rowHits E.initial E.word i l (E.fall c h i.val)=[] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro y hit
  obtain ⟨visit,live⟩:=(E.falling_hit span endpt clock).1 hit
  have upper:=((E.falling_live span endpt (Nat.le_succ_of_le clock) (E.on_initial visit)).1 live).2
  have notOwn : E.atom (E.word i)≠c:=fun own=>above.not_ge ((E.falling_own span endpt clock).1 own).2
  have si : s < i:=lt_of_le_of_ne early (fun eq=>notOwn (eq ▸ start))
  obtain ⟨side,q,al,raw⟩:=endpt
  subst c
  have ownerSide:=(E.foreign_order (si.trans_le clock) si al live raw visit).2 side
  exact notOwn (le_antisymm ownerSide (live.1 ▸ color_mono E.forks (upper.trans above.le)))

theorem cap_names (N : Nat) (base : ∀y∈E.initial,y≤N) (i : Fin E.dates) : ∀y∈E.state i,y≤N := by
  intro y ym
  have inList:=mem_iff_mem_toKeyList.1 ym
  change y∈(splaySeq E.initial E.word i.castSucc).toKeyList at inList
  rw [seq_keys] at inList
  exact base y (mem_iff_mem_toKeyList.2 inList)

#print axioms rising_idle
#print axioms falling_idle
end
end SplayLaminar.Preorder.PartialExecution
