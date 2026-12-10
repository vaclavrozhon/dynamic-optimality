module
public import SplayLaminar.AtomChain
import Mathlib.Tactic

/-! The owner groups partition the original physical ranks. An excluded
row cannot visit any surviving member of an atom; this statement concerns
the true physical search before any hypothetical passive retirement. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary Finset Classical
noncomputable section

def Owns (R : Finset Nat) (q : Request) (x : Nat) := q.key∈R ∧ (x=q.key ∨ Dropped R q x)
theorem owned_inside {R : Finset Nat} {q : Request} {x : Nat} (h : Owns R q x) : x∈q.tree :=
  h.2.elim (fun eq=>eq ▸ request_key q) dropped_mem

theorem owner_exists (Q : BinaryTree Nat) (R : Finset Nat)
    (closed : ∀q∈requests Q,∀z∈R,z∈q.tree→q.key∈R) (some : ∃z∈R,z∈Q) {y : Nat} (ym : y∈Q) :
    ∃q∈requests Q,Owns R q y := by
  induction Q with
  | nil => exact False.elim (not_mem_nil _ ym)
  | node k l r il ir =>
    let root : Request := ⟨k,l,r⟩
    have mroot : root∈requests (.node k l r) := List.mem_cons_self
    obtain ⟨z,zr,zm⟩ := some
    have ownroot := closed _ mroot _ zr zm
    have inLeft {v : Request} (vm : v∈requests l) : v∈requests (.node k l r) :=
      List.mem_cons_of_mem _ (List.mem_append_left _ vm)
    have inRight {v : Request} (vm : v∈requests r) : v∈requests (.node k l r) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ vm)
    rcases mem_node_iff.1 ym with atRoot|yl|yr
    · exact ⟨root,mroot,ownroot,.inl atRoot⟩
    · by_cases live : ∃x∈R,x∈l
      · obtain ⟨q,qm,owner⟩ := il (fun _ vm=>closed _ (inLeft vm)) live yl
        exact ⟨q,inLeft qm,owner⟩
      · exact ⟨root,mroot,ownroot,.inr (.inl ⟨yl,fun v vm here=>live ⟨v,vm,here⟩⟩)⟩
    · by_cases live : ∃x∈R,x∈r
      · obtain ⟨q,qm,owner⟩ := ir (fun _ vm=>closed _ (inRight vm)) live yr
        exact ⟨q,inRight qm,owner⟩
      · exact ⟨root,mroot,ownroot,.inr (.inr ⟨yr,fun v vm here=>live ⟨v,vm,here⟩⟩)⟩

namespace Execution
variable (H : Execution)
theorem owned_color {R : Finset Nat} {q : Request} {x : Nat} (qm : q∈requests H.input)
    (h : Owns R q x) : color (H.forkNames R) x=color (H.forkNames R) q.key :=
  h.2.elim (fun eq=>congrArg _ eq) (H.dropped_color qm)

theorem owner_date_unique {R : Finset Nat} {s t x : Nat} (ms : s<H.dates) (mt : t<H.dates)
    (a : Owns R (H.row s) x) (b : Owns R (H.row t) x) : s=t := by
  wlog st : s≤t generalizing s t
  · exact (this mt ms b a (Nat.le_of_not_ge st)).symm
  by_contra diff
  have comp := lt_of_le_of_ne st diff
  have cur := owned_inside b
  rcases a.2 with atSource|drop
  · exact (H.after comp mt).1 (atSource ▸ cur)
  · have ym : x∈H.allNames := List.mem_toFinset.2 (mem_iff_mem_toKeyList.1
      ((request_branch (H.row_mem mt)).key_mem cur))
    exact H.discard_before comp (mem_filter.2 ⟨mem_range.2 mt,b.1⟩) (mem_filter.2 ⟨ym,drop⟩) cur

def Alive (R : Finset Nat) (c t x : Nat) :=
  color (H.forkNames R) x=c ∧ ∃v∈H.rowsOf R,t≤v ∧ Owns R (H.row v) x

theorem live_fresh {R : Finset Nat} {c t x : Nat} (alive : H.Alive R c t x) : ¬H.old t x := by
  obtain ⟨_,v,vm,tv,owner⟩ := alive
  have valid := mem_range.1 (mem_filter.1 vm).1
  rintro ⟨u,ut,ux⟩
  exact (H.after (ut.trans_le tv) valid).1 (ux ▸ owned_inside owner)

theorem touch_ancestor {R : Finset Nat} {u v x : Nat} (vm : v∈H.rowsOf R) (uv : u≤v)
    (owner : Owns R (H.row v) x) (touch : x∈(H.atDate u).hits) :
    WholeSubtree (H.row v).tree (H.row u).tree := by
  rcases uv.eq_or_lt with eq|uv
  · rw [eq];exact .root
  have valid := mem_range.1 (mem_filter.1 vm).1
  have future := owned_inside owner
  exact (H.after uv valid).2 x (H.future_subtree uv valid future touch) future

theorem retained_touch {R : Finset Nat} (closed : H.Closed R) {c u x : Nat}
    (alive : H.Alive R c u x) (touch : x∈(H.atDate u).hits) : u∈H.rowsOf R := by
  obtain ⟨_,v,vm,uv,owner⟩ := alive
  have valid := mem_range.1 (mem_filter.1 vm).1
  have um := uv.trans_lt valid
  have sub := H.touch_ancestor vm uv owner touch
  exact mem_filter.2 ⟨mem_range.2 um,closed _ (H.row_mem um) _ owner.1 (sub.key_mem (request_key _))⟩

theorem after_own {R : Finset Nat} (closed : H.Closed R) {s u x : Nat} (sm : s∈H.rowsOf R) (su : s<u)
    (alive : H.Alive R (color (H.forkNames R) (H.row s).key) u x) (touch : x∈(H.atDate u).hits) :
    WholeSubtree (H.row u).tree (H.row s).tree := by
  obtain ⟨equ,v,vm,uv,owner⟩ := alive
  have vv := mem_range.1 (mem_filter.1 vm).1
  have vOwn := H.owned_color (H.row_mem vv) owner
  have later := H.atom_chain closed sm vm (su.trans_le uv) (equ.symm.trans vOwn)
  have now := H.touch_ancestor vm uv owner touch
  exact (H.after su (uv.trans_lt vv)).2 _ (later.key_mem (request_key _)) (now.key_mem (request_key _))

#print axioms retained_touch
#print axioms after_own
end Execution
end
end SplayLaminar.Preorder
