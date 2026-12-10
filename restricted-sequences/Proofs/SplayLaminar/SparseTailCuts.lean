import SplayLaminar.SparseAtomCuts
import SplayLaminar.TailSlab

/-! Two closed physical arms about the last pending true owner. Its
pivot stays in both arms, including when no other query survives. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

def tailLo (c z l t : Nat) : Nat := Nat.rec l (fun j prev=>if E.atom (E.skeleton.row j).key=c ∧
  (E.skeleton.row j).key<z then max prev ((E.skeleton.row j).key+1) else prev) t
def tailHi (c z h t : Nat) : Nat := Nat.rec h (fun j prev=>if E.atom (E.skeleton.row j).key=c ∧
  z<(E.skeleton.row j).key then min prev ((E.skeleton.row j).key-1) else prev) t

theorem tail_turn {c : Nat} {i k : Fin E.dates} (col : E.atom (E.word i)=c) (last : E.atom (E.word k)=c)
    (ik : i<k) :
    (E.word i<E.word k ∧ (∃r,r∈(E.skeleton.row i.val).right) ∧ ∀l,l∉(E.skeleton.row i.val).left) ∨
    (E.word k<E.word i ∧ (∃l,l∈(E.skeleton.row i.val).left) ∧ ∀r,r∉(E.skeleton.row i.val).right) := by
  have mem (x : Nat) : x∈E.skeleton.allNames ↔ x∈E.input:=by
    change x∈E.input.toKeyList.toFinset ↔ x∈E.input
    rw [List.mem_toFinset,mem_iff_mem_toKeyList]
  have own (j : Fin E.dates) (eq : E.atom (E.word j)=c) : j.val∈E.skeleton.atomOwners E.skeleton.allNames c:=by
    apply mem_filter.2
    exact ⟨E.skeleton.rows_all ▸ mem_range.2 j.isLt,eq⟩
  have lift {t : BinaryTree Nat} {j : Fin E.dates} (xm : ∀x∈t,x∈(E.skeleton.row j.val).tree)
      (h : ∀x∈E.skeleton.allNames,x∉t) : ∀x,x∉t := by
    intro x inside
    exact h x ((mem x).2 ((request_branch (E.skeleton.row_mem j.isLt)).key_mem (xm _ inside))) inside
  rcases E.skeleton.tail_turn E.skeleton.all_closed (own i col) (own k last) ik with a|b
  · obtain ⟨lt,⟨r,_,hr⟩,no⟩:=a
    exact .inl ⟨lt,⟨r,hr⟩,lift (fun _ h=>mem_node_iff.2 (.inr (.inl h))) no⟩
  · obtain ⟨lt,⟨l,_,hl⟩,no⟩:=b
    exact .inr ⟨lt,⟨l,hl⟩,lift (fun _ h=>mem_node_iff.2 (.inr (.inr h))) no⟩

theorem tail_live {c l h t y : Nat} {k : Fin E.dates} (span : E.Span c l h) (last : E.atom (E.word k)=c)
    (before : t≤k.val) (original : y∈E.initial) : E.Alive c t y ↔
      E.tailLo c (E.word k) l t≤y ∧ y≤E.tailHi c (E.word k) h t := by
  induction t with
  | zero => exact (E.alive_zero (Nat.zero_lt_of_lt k.isLt)).trans (span.2 _ original)
  | succ t ih =>
    have tk:t<k.val:=before
    let i:Fin E.dates:=⟨t,tk.trans k.isLt⟩
    have previous:=ih tk.le
    change E.Alive c (t+1) y ↔
      (if E.atom (E.word i)=c ∧ E.word i<E.word k then max (E.tailLo c (E.word k) l t) (E.word i+1)
        else E.tailLo c (E.word k) l t)≤y ∧
      y≤(if E.atom (E.word i)=c ∧ E.word k<E.word i then min (E.tailHi c (E.word k) h t) (E.word i-1)
        else E.tailHi c (E.word k) h t)
    by_cases own:E.atom (E.word i)=c
    · rcases E.tail_turn own last tk with ⟨lt,r,no⟩|⟨gt,l',no⟩
      · have next:=E.after_min (y:=y) r no
        rw [own] at next
        rw [next,previous,ite_eq_left ⟨own,lt⟩,ite_eq_right (fun x=>lt_asymm lt x.2)];omega
      · have next:=E.after_max (y:=y) l' no
        rw [own] at next
        rw [next,previous,ite_eq_right (fun x=>lt_asymm gt x.2),ite_eq_left ⟨own,gt⟩];omega
    · rw [E.other_unchanged own,previous,ite_eq_right (fun x=>own x.1),ite_eq_right (fun x=>own x.1)]

theorem center_live {c l h t : Nat} {k : Fin E.dates} (span : E.Span c l h) (last : E.atom (E.word k)=c)
    (before : t≤k.val) : E.tailLo c (E.word k) l t≤E.word k ∧ E.word k≤E.tailHi c (E.word k) h t :=
  (E.tail_live span last before (E.present k)).1 ⟨last,k,before,E.own_source k⟩

theorem lower_hits {c l h y : Nat} {i k : Fin E.dates} (span : E.Span c l h) (last : E.atom (E.word k)=c)
    (before : i≤k) : y∈rowHits E.initial E.word i (E.tailLo c (E.word k) l i.val) (E.word k) ↔
    y∈E.skeleton.sparseHits E.initial i ∧ E.Alive c i.val y ∧ y≤E.word k := by
  rw [E.rowHits_iff]
  apply and_congr_right
  intro hit
  rw [E.tail_live span last before (E.on_initial hit)]
  have hold:=E.center_live span last before
  omega

theorem upper_hits {c l h y : Nat} {i k : Fin E.dates} (span : E.Span c l h) (last : E.atom (E.word k)=c)
    (before : i≤k) : y∈rowHits E.initial E.word i (E.word k) (E.tailHi c (E.word k) h i.val) ↔
    y∈E.skeleton.sparseHits E.initial i ∧ E.Alive c i.val y ∧ E.word k≤y := by
  rw [E.rowHits_iff]
  apply and_congr_right
  intro hit
  rw [E.tail_live span last before (E.on_initial hit)]
  have hold:=E.center_live span last before
  omega

#print axioms tail_live
#print axioms upper_hits
end
end SplayLaminar.Preorder.PartialExecution
