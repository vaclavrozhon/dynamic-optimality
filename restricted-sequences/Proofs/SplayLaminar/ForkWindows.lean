module
public import SplayLaminar.Fresh
public import SplayLaminar.ForkBand
public import SplayLaminar.Windows
import Mathlib.Tactic

/-! The active fork hull is defined directly from the actual preorder
input, independently of the initial physical tree, for every chosen set
of fork names. Its full chronological window law is a theorem of native
ordinary bottom-up Splay. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset Classical
noncomputable section

structure Execution where
  input : BinaryTree Nat
  initial : BinaryTree Nat
  inputBST : input.IsBST
  initialBST : initial.IsBST
  same : ∀x,x∈initial ↔ x∈input

namespace Execution
variable (H : Execution)
def events := trace H.initial (requests H.input)
def atDate (t : Nat) := H.events[t]?.getD default
def row (t : Nat) := (H.atDate t).request
def dates := H.events.length

theorem at_eq {t : Nat} (ht : t<H.dates) : H.atDate t=H.events[t] := by
  simp only [atDate,List.getElem?_eq_getElem ht,Option.getD_some]

theorem row_mem {t : Nat} (ht : t<H.dates) : H.row t∈requests H.input :=
  by
    unfold row
    rw [H.at_eq ht]
    exact entry_in (T:=H.initial) (xs:=requests H.input) (List.getElem_mem ht)

theorem after {t v : Nat} (tv : t<v) (vok : v<H.dates) : Follows (H.row t) (H.row v) := by
  have all : H.events.Pairwise (fun a b=>Follows a.request b.request) := by
    apply List.pairwise_map.1
    rw [show H.events.map Event.request=requests H.input from trace_keys _ _]
    exact request_order H.input H.inputBST
  unfold row
  rw [H.at_eq (tv.trans vok),H.at_eq vok]
  exact List.pairwise_iff_getElem.1 all t v (tv.trans vok) vok tv

theorem future {t v : Nat} (tv : t<v) (vok : v<H.dates) :
    (H.row v).key∈(H.atDate t).hits → (H.row v).key∈(H.row t).tree := by
  have all := future_hits H.input H.initial H.inputBST H.initialBST (fun x h=>(H.same x).2 h)
  unfold row
  rw [H.at_eq (tv.trans vok),H.at_eq vok]
  exact List.pairwise_iff_getElem.1 all t v (tv.trans vok) vok tv

theorem outside_history {T : BinaryTree Nat} {xs : List Request} {e : Event}
    (mem : e∈trace T xs) {y : Nat} (hit : y∈e.hits) : y∈T := by
  induction xs generalizing e T with
  | nil => simp [trace] at mem
  | cons q qs ih =>
    rcases List.mem_cons.1 mem with eq|rest
    · subst e;exact visited_mem hit
    · exact (key_splay T q.key _).1 (ih rest hit)

theorem on_input {t x : Nat} (ht : t<H.dates) (hit : x∈(H.atDate t).hits) : x∈H.input := by
  rw [H.at_eq ht] at hit
  exact (H.same _).1 (outside_history (T:=H.initial) (xs:=requests H.input) (List.getElem_mem ht) hit)

theorem query_date {x : Nat} (xm : x∈H.input) : ∃t,t<H.dates ∧ (H.row t).key=x := by
  obtain ⟨v,vm,vx⟩ := key_in_requests xm
  have same : H.events.map Event.request=requests H.input := trace_keys _ _
  rw [←same] at vm
  obtain ⟨e,em,rfl⟩ := List.mem_map.1 vm
  obtain ⟨t,ht,eq⟩ := List.getElem_of_mem em
  exact ⟨t,ht,by simpa only [row,H.at_eq ht,eq] using vx⟩

theorem future_subtree {u t x : Nat} (ut : u<t) (ht : t<H.dates)
    (xm : x∈(H.row t).tree) (hit : x∈(H.atDate u).hits) : x∈(H.row u).tree := by
  obtain ⟨v,hv,atV⟩ := H.query_date ((request_branch (H.row_mem ht)).key_mem xm)
  have tv : t≤v := by
    by_contra! vt
    exact (H.after vt ht).1 (atV ▸ xm)
  exact atV ▸ H.future (ut.trans_le tv) hv (atV ▸ hit)

def Positive (D : Finset Nat) (t : Nat) : Prop := t<H.dates ∧ (forks D (H.row t)).Nonempty
def active (D : Finset Nat) (t : Nat) : Finset Band := if H.Positive D t then {hull D (H.row t)} else ∅

theorem mem_active {D : Finset Nat} {t : Nat} {F : Band} :
    F∈H.active D t ↔ H.Positive D t ∧ F=hull D (H.row t) := by
  by_cases pos : H.Positive D t <;> simp [active,pos]

def windows (D : Finset Nat) : Windows (2*D.card+1) where
  active := H.active D
  visited := fun t i=>t<H.dates ∧ ∃x∈(H.atDate t).hits,color D x=i
  query := fun t i=>t<H.dates ∧ color D (H.row t).key=i
  valid := by
    intro t F fm
    obtain ⟨pos,rfl⟩ := H.mem_active.1 fm
    exact hull_valid pos.2
  disjoint := by
    intro t A am B bm _
    exact (H.mem_active.1 am).2.trans (H.mem_active.1 bm).2.symm
  shrinks := by
    intro s t A B st am bm join
    obtain ⟨ps,rfl⟩ := H.mem_active.1 am
    obtain ⟨pt,rfl⟩ := H.mem_active.1 bm
    rcases st.eq_or_lt with rfl|st
    · exact ⟨le_refl _,le_refl _⟩
    obtain ⟨x,xs,xt⟩ := hull_overlap H.inputBST (H.row_mem ps.1) (H.row_mem pt.1) ps.2 pt.2 join
    exact hull_order ((H.after st pt.1).2 x xs xt) pt.2
  between := by
    intro s u t A B i su ut am bm join bi raw
    obtain ⟨ps,rfl⟩ := H.mem_active.1 am
    obtain ⟨pt,rfl⟩ := H.mem_active.1 bm
    obtain ⟨hu,x,hx,rfl⟩ := raw
    have xt := hull_sound H.inputBST (H.row_mem pt.1) (H.on_input hu hx) bi
    have xu := H.future_subtree ut pt.1 xt hx
    have down := (H.after ut pt.1).2 x xu xt
    obtain ⟨z,zs,zt⟩ := hull_overlap H.inputBST (H.row_mem ps.1) (H.row_mem pt.1) ps.2 pt.2 join
    have up := (H.after su hu).2 z zs (down.key_mem zt)
    obtain ⟨w,wm⟩ := pt.2
    have pu : (forks D (H.row u)).Nonempty :=
      ⟨w,mem_filter.2 ⟨(mem_filter.1 wm).1,down.key_mem (mem_filter.1 wm).2⟩⟩
    exact ⟨_,H.mem_active.2 ⟨⟨hu,pu⟩,rfl⟩,hull_order down pt.2,hull_order up pu⟩
  virgin := by
    intro u t i A ut queried am has
    obtain ⟨um,rfl⟩ := queried
    obtain ⟨tpos,rfl⟩ := H.mem_active.1 am
    exact (H.after ut tpos.1).1 (hull_sound H.inputBST (H.row_mem tpos.1)
      (request_in (H.row_mem um)) has)

#print axioms windows
end Execution
end
end SplayLaminar.Preorder
