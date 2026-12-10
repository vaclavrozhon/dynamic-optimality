import SplayLaminar.MixedSchedule
import SplayLaminar.RetainedSubtreeWindow

/-! Native execution of locally oriented depth-first searches. The state at each
date is the state produced by all preceding requests in the chosen order. -/
namespace SplayLaminar.Mixed
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe SplayLaminar.Preorder Finset Classical
noncomputable section

structure Execution extends Preorder.Execution where
  rightFirst : Nat → Bool

namespace Execution
variable (H : Execution)
def events := trace H.initial (Mixed.requests H.rightFirst H.input)
def atDate (t : Nat) := H.events[t]?.getD default
def row (t : Nat) := (H.atDate t).request
def dates := H.events.length
def word (i : Fin H.dates) := (H.row i.val).key
def path (t : Nat) := (H.atDate t).hits
def old (t x : Nat) : Prop := ∃u<t,(H.row u).key=x
def frames (t : Nat) := ((descend (H.atDate t).state (H.row t).key).2.map Frame.key)
def historical (K : Finset Nat) := ∑t∈K,((H.frames t).filter (fun x=>decide (H.old t x))).length
def rowCost (K : Finset Nat) := ∑t∈K,(H.atDate t).hits.length
def allRows := range H.dates

theorem at_eq {t : Nat} (ht : t<H.dates) : H.atDate t=H.events[t] := by
  simp only [atDate,List.getElem?_eq_getElem ht,Option.getD_some]

theorem scheduled_mem {t : Nat} (ht : t<H.dates) : H.row t∈Mixed.requests H.rightFirst H.input := by
  unfold row
  rw [H.at_eq ht]
  exact entry_in (T:=H.initial) (List.getElem_mem ht)

theorem row_mem {t : Nat} (ht : t<H.dates) : H.row t∈Preorder.requests H.input :=
  (same_requests _ _).mem_iff.mp (H.scheduled_mem ht)

theorem after {t v : Nat} (tv : t<v) (vok : v<H.dates) : Follows (H.row t) (H.row v) := by
  have all : H.events.Pairwise (fun a b=>Follows a.request b.request) := by
    apply List.pairwise_map.1
    rw [show H.events.map Event.request=Mixed.requests H.rightFirst H.input from trace_keys _ _]
    exact schedule_order H.input H.rightFirst H.inputBST
  unfold row
  rw [H.at_eq (tv.trans vok),H.at_eq vok]
  exact List.pairwise_iff_getElem.1 all t v (tv.trans vok) vok tv

theorem future {t v : Nat} (tv : t<v) (vok : v<H.dates) :
    (H.row v).key∈(H.atDate t).hits → (H.row v).key∈(H.row t).tree := by
  have all := schedule_future H.input H.initial H.rightFirst H.inputBST H.initialBST (fun x h=>(H.same x).2 h)
  unfold row
  rw [H.at_eq (tv.trans vok),H.at_eq vok]
  exact List.pairwise_iff_getElem.1 all t v (tv.trans vok) vok tv

theorem on_input {t x : Nat} (ht : t<H.dates) (hit : x∈(H.atDate t).hits) : x∈H.input := by
  rw [H.at_eq ht] at hit
  exact (H.same _).1 (Preorder.Execution.outside_history (T:=H.initial) (xs:=Mixed.requests H.rightFirst H.input) (List.getElem_mem ht) hit)

theorem query_date {x : Nat} (xm : x∈H.input) : ∃t,t<H.dates ∧ (H.row t).key=x := by
  obtain ⟨v,v0,vx⟩ := key_in_requests xm
  have vm := (same_requests _ H.rightFirst).mem_iff.mpr v0
  have same : H.events.map Event.request=Mixed.requests H.rightFirst H.input := trace_keys _ _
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

theorem row_injective {s t : Nat} (hs : s<H.dates) (ht : t<H.dates)
    (eq : (H.row s).key=(H.row t).key) : s=t := by
  rcases lt_trichotomy s t with st|eqst|ts
  · exact False.elim ((H.after st ht).1 (eq ▸ request_key _))
  · exact eqst
  · exact False.elim ((H.after ts hs).1 (eq ▸ request_key _))

theorem word_injective : Function.Injective H.word := fun i j h=>Fin.ext (H.row_injective i.isLt j.isLt h)

theorem state_agrees : ∀i : Fin H.dates,(H.atDate i.val).state = splaySeq H.initial H.word i.castSucc := by
  intro i
  have exactAt (k : Nat) (h : k<H.dates) :
      (H.atDate k).state = splaySeq H.initial H.word ⟨k,by omega⟩ := by
    induction k with
    | zero =>
      rw [H.at_eq h]
      exact trace_zero H.initial h
    | succ k ih =>
      have prev : k<H.dates := by omega
      let index : Fin H.dates := ⟨k,prev⟩
      change _=splaySeq H.initial H.word index.succ
      rw [splaySeq_succ]
      have curr := ih prev
      change (H.atDate k).state=splaySeq H.initial H.word index.castSucc at curr
      rw [←curr]
      change _=splay (H.atDate k).state (H.atDate k).request.key
      rw [H.at_eq h,H.at_eq prev]
      exact trace_next _ h
  exact exactAt i.val i.isLt

theorem actual_cost :
    (H.rowCost (range H.dates) : ℝ) = splay.sequence_cost H.initial H.word + H.dates := by
  have inside (i : Fin H.dates) : H.word i∈H.initial :=
    (H.same _).2 (request_in (H.row_mem i.isLt))
  rw [seq_cost H.word H.initialBST inside]
  change ((∑t∈range H.dates,(H.atDate t).hits.length : Nat):ℝ)=_
  rw [Nat.cast_sum,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change ((visited (H.atDate i.val).state (H.word i)).length : ℝ)=_
  rw [H.state_agrees i]

theorem native_bst {t : Nat} (tm : t<H.dates) : (H.atDate t).state.IsBST := by
  have eq := H.state_agrees ⟨t,tm⟩
  change (H.atDate t).state=_ at eq
  rw [eq]
  exact seq_bst H.initialBST _ _

theorem native_has {t : Nat} (tm : t<H.dates) : (H.row t).key∈(H.atDate t).state := by
  have eq := H.state_agrees ⟨t,tm⟩
  change (H.atDate t).state=_ at eq
  rw [eq]
  exact seq_member ((H.same _).2 (request_in (H.row_mem tm))) _ _

theorem self_not_old {t : Nat} (tm : t<H.dates) : ¬H.old t (H.row t).key := by
  rintro ⟨u,ut,eq⟩
  exact (Nat.ne_of_lt ut) (H.row_injective (ut.trans tm) tm eq)

theorem fresh_iff {t x : Nat} (tm : t<H.dates) (hit : x∈(H.atDate t).hits) :
    ¬H.old t x ↔ x∈(H.row t).tree := by
  constructor
  · intro fresh
    obtain ⟨u,um,eq⟩ := H.query_date (H.on_input tm hit)
    rcases lt_trichotomy u t with ut|ut|tu
    · exact False.elim (fresh ⟨u,ut,eq⟩)
    · subst u;exact eq ▸ request_key _
    · exact eq ▸ H.future tu um (eq ▸ hit)
  · intro inside
    rintro ⟨u,ut,ux⟩
    exact (H.after ut tm).1 (ux ▸ inside)

def freshNames (t : Nat) := ((H.atDate t).hits.filter (fun x=>decide (¬H.old t x))).toFinset

theorem mem_fresh {t x : Nat} (tm : t<H.dates) :
    x∈H.freshNames t ↔ x∈(H.atDate t).hits ∧ x∈(H.row t).tree := by
  simp only [freshNames,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_congr_right (fun h=>H.fresh_iff tm h)

theorem exact_row_cost {t : Nat} (tm : t<H.dates) :
    (H.atDate t).hits.length=(H.freshNames t).card+
      ((H.frames t).filter (fun x=>decide (H.old t x))).length := by
  let h := (H.atDate t).hits
  let old := fun x=>decide (H.old t x)
  have rootNew : old (H.row t).key=false := decide_eq_false (H.self_not_old tm)
  have shape : h=(H.frames t).reverse++[(H.row t).key] :=
    visited_native (H.native_bst tm) (H.native_has tm)
  have oldEq : (h.filter old).length=((H.frames t).filter old).length := by
    rw [shape,List.filter_append,List.filter_reverse]
    simp [rootNew]
  have nodup : h.Nodup := hits_nodup _ (H.native_bst tm) _
  have fresh_count : (H.freshNames t).card=(h.filter (fun x=>!old x)).length := by
    unfold freshNames
    have e : (fun x=>decide (¬H.old t x))=(fun x=>!(old x)) := by
      funext x;simp [old]
    rw [e,List.toFinset_card_of_nodup (nodup.filter _)]
  calc
    h.length = (h.filter (fun x=>!old x)).length+(h.filter old).length := by
      simpa [List.countP_eq_length_filter,Nat.add_comm] using (List.length_eq_countP_add_countP old (l:=h))
    _ = _ := by rw [←fresh_count,oldEq]

theorem split_cost {K : Finset Nat} (valid : K⊆H.allRows) :
    H.rowCost K=(∑t∈K,(H.freshNames t).card)+H.historical K := by
  unfold rowCost historical
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun t tm=>H.exact_row_cost (mem_range.1 (valid tm)))

theorem dates_eq : H.dates=H.input.num_nodes := by
  have a:=congrArg List.length (trace_keys H.initial (Mixed.requests H.rightFirst H.input))
  have b: (Mixed.requests H.rightFirst H.input).length=(Preorder.requests H.input).length :=
    (same_requests _ _).length_eq
  have c:(Preorder.requests H.input).length=H.input.num_nodes := by
    induction H.input with
    | nil => rfl
    | node k l r il ir => simp [Preorder.requests,BinaryTree.num_nodes,il,ir];omega
  simpa only [List.length_map,events,dates] using a.trans (b.trans c)

private theorem subtree_window_rows {Q : BinaryTree Nat} (sub : WholeSubtree Q H.input) :
    ∃a b:Fin (H.dates+1), a≤b ∧ ∀i:Fin H.dates, i∈during a b ↔ H.row i∈(Mixed.requests H.rightFirst Q) := by
  obtain ⟨L,U,eq⟩ := Mixed.subtree_slice H.rightFirst sub
  have seq : H.events.map Event.request = L++((Mixed.requests H.rightFirst Q)++U) := (trace_keys ..).trans eq
  have size : H.dates=L.length+((Mixed.requests H.rightFirst Q)).length+U.length := by
    simpa [dates,List.length_append,Nat.add_assoc] using congrArg List.length seq
  let a : Fin (H.dates+1) := ⟨L.length, by omega⟩
  let b : Fin (H.dates+1) := ⟨L.length+((Mixed.requests H.rightFirst Q)).length, by omega⟩
  have mid (j:Nat) (mem:j<((Mixed.requests H.rightFirst Q)).length) : H.row (L.length+j)=((Mixed.requests H.rightFirst Q))[j] := by
    have bound : L.length+j<H.dates := by omega
    have atJ := congrArg (fun (rs:List Request)=>rs[L.length+j]?) seq
    simp only [List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some,
      List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getElem?_append_left mem,List.getElem?_eq_getElem mem,Option.some.injEq] at atJ
    simpa [row,H.at_eq bound] using atJ
  refine ⟨a,b,by change L.length≤L.length+((Mixed.requests H.rightFirst Q)).length;omega,?_⟩
  intro i
  rw [during_mem]
  change (L.length ≤ (i.val) ∧ (i.val) < L.length+((Mixed.requests H.rightFirst Q)).length) ↔ _
  constructor
  · rintro ⟨lo,hi⟩
    have inside : i.val-L.length < ((Mixed.requests H.rightFirst Q)).length := by omega
    have ind : L.length+(i.val-L.length)=i.val := by omega
    have here := (mid _ inside).symm ▸ List.getElem_mem (l:=(Mixed.requests H.rightFirst Q)) inside
    rw [ind] at here
    exact here
  · intro found
    obtain ⟨j,limit,eqKey⟩ := List.getElem_of_mem found
    have time := H.row_injective (show L.length+j<H.dates by omega) i.isLt (congrArg Request.key ((mid j limit).trans eqKey))
    omega

theorem subtree_row_mem {Q : BinaryTree Nat} (sub : WholeSubtree Q H.input) (i : Fin H.dates) :
    H.row i∈(Mixed.requests H.rightFirst Q) ↔ H.word i∈Q := by
  refine ⟨in_tree,?_⟩
  intro inside
  obtain ⟨q,q0,key⟩ := key_in_requests inside
  have qm := (same_requests _ H.rightFirst).mem_iff.mpr q0
  obtain ⟨L,U,eq⟩ := Mixed.subtree_slice H.rightFirst sub
  have all : q∈Mixed.requests H.rightFirst H.input := by rw [eq];exact List.mem_append_right _ (List.mem_append_left _ qm)
  exact (H.toExecution.request_unique (H.row_mem i.isLt) ((same_requests _ _).mem_iff.mp all) key.symm).symm ▸ qm

theorem subtree_window {Q : BinaryTree Nat} (sub : WholeSubtree Q H.input) :
    ∃a b:Fin (H.dates+1), a≤b ∧ ∀i:Fin H.dates, i∈during a b ↔ H.word i∈Q := by
  obtain ⟨a,b,ab,when⟩ := H.subtree_window_rows sub
  exact ⟨a,b,ab,fun i=>(when i).trans (H.subtree_row_mem sub i)⟩

theorem subtree_fresh {Q : BinaryTree Nat} (sub : WholeSubtree Q H.input) {i : Fin H.dates}
    (inside:H.word i∈Q) {y:Nat} (hit:y∈H.freshNames i) : y∈Q :=
  (request_branch ((same_requests _ _).mem_iff.mp ((H.subtree_row_mem sub i).2 inside))).key_mem ((H.mem_fresh i.isLt).1 hit).2


end Execution
end
end SplayLaminar.Mixed
#print axioms SplayLaminar.Mixed.Execution.fresh_iff
#print axioms SplayLaminar.Mixed.Execution.subtree_window
