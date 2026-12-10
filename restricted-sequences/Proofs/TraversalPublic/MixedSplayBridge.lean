import TraversalPublic.MixedSplaySpecification
import SplayLaminar.MixedExecution
import SplayLaminar.TraversalLinearBridge

/-! A sign at an original node is transported along the same increasing
renaming as both input trees. Every request and its physical price are
retained by the relabeling. -/
namespace TraversalReview
open BinaryTree SplayTree SplayPath SplayOrdinary SplayTraversal.Public SplayTraversal.Physical Finset
open SplayLaminar.Preorder
noncomputable section

private theorem oriented_agrees {α:Type} (Q:BinaryTree α) (f:α→Bool) :
    orientedPreorder f Q = DequeSplit.Mixed.oriented Q f := by
  induction Q with
  | nil => rfl
  | node x l r il ir => simp [orientedPreorder,DequeSplit.Mixed.oriented,il,ir]

theorem oriented_length {α:Type} (Q:BinaryTree α) (f:α→Bool) :
    (orientedPreorder f Q).length=Q.num_nodes := by
  induction Q with
  | nil => rfl
  | node x l r il ir => cases eq:f x <;> simp [orientedPreorder,eq,il,ir,BinaryTree.num_nodes] <;> omega

private theorem trace_visits (P : BinaryTree Nat) (w : List Request) (bst : P.IsBST)
    (has : ∀q∈w,q.key∈P) :
    ((trace P w).map (fun e=>e.hits.length)).sum=VisitCost P (w.map Request.key) := by
  induction w generalizing P with
  | nil => rfl
  | cons q qs ih =>
    have seen := visited_native bst (has q List.mem_cons_self)
    have more := ih (splay P q.key) (IsBST_splay P q.key bst)
      (fun v hv=>(key_splay ..).2 (has v (List.mem_cons_of_mem q hv)))
    simpa [trace,List.sum_cons,VisitCost,Event.hits,seen] using
      congrArg (fun n=>(descend P q.key).2.length+1+n) more

private theorem native_visits (H:SplayLaminar.Mixed.Execution) :
    H.rowCost H.allRows=VisitCost H.initial (orientedPreorder H.rightFirst H.input) := by
  have bill : H.rowCost H.allRows=((H.events.map (fun e=>e.hits.length)).sum) := by
    unfold SplayLaminar.Mixed.Execution.rowCost SplayLaminar.Mixed.Execution.allRows
    rw [←Fin.sum_univ_eq_sum_range]
    exact (sum_congr rfl (fun i _=>congrArg (fun e:Event=>e.hits.length) (H.at_eq i.isLt))).trans
      (Fin.sum_univ_fun_getElem H.events (fun e=>e.hits.length))
  rw [bill,oriented_agrees,←SplayLaminar.Mixed.keys]
  exact trace_visits _ _ H.initialBST (fun q m=>(H.same _).2 (SplayLaminar.Mixed.in_tree m))

variable {α:Type} [LinearOrder α]

private def liftedFlag (S:Finset α) (f:α→Bool) (k:Nat) : Bool := by
  classical
  exact if h:∃x∈S,rankOf S x=k then f h.choose else false

private theorem liftedFlag_rank {S:Finset α} (f:α→Bool) {x:α} (xm:x∈S) :
    liftedFlag S f (rankOf S x)=f x := by
  have yes:∃z∈S,rankOf S z=rankOf S x:=⟨x,xm,rfl⟩
  unfold liftedFlag
  rw [dite_eq_left yes]
  congr 1
  have eq:=yes.choose_spec.2
  rcases lt_trichotomy yes.choose x with h|h|h
  · exact (eq.not_lt (rank_increasing _ yes.choose_spec.1 h)).elim
  · exact h
  · exact (eq.symm.not_lt (rank_increasing _ xm h)).elim

omit [LinearOrder α] in
private theorem oriented_map {β:Type} (Q:BinaryTree α) (r:α→β) (f:α→Bool) (g:β→Bool)
    (agree:∀x∈Q,g (r x)=f x) :
    orientedPreorder g (Q.map r)=(orientedPreorder f Q).map r := by
  induction Q with
  | nil => rfl
  | node x l t il it =>
    have left:=il (fun y h=>agree y (.left h))
    have right:=it (fun y h=>agree y (.right h))
    cases eq:f x <;> simp [BinaryTree.map,orientedPreorder,agree x Mem.here,eq,left,right]

theorem mixed_splay_from_native {C:Nat} (positive:0<C)
    (pricing:∀H:SplayLaminar.Mixed.Execution,H.rowCost H.allRows≤C*H.dates) :
    MixedSplayTraversalBound := by
  refine ⟨C,positive,?_⟩
  intro α order P Q f pb qb same
  have keys : P.toKeyList=Q.toKeyList :=
    ((IsBST_iff_toKeyList_sorted P).mp pb).eq_of_mem_iff ((IsBST_iff_toKeyList_sorted Q).mp qb)
      (fun x=>by simpa only [←mem_iff_mem_toKeyList] using same x)
  let S:=P.toKeyList.toFinset
  let r:=rankOf S
  let w:=orientedPreorder f Q
  let H:SplayLaminar.Mixed.Execution:=⟨from_trees P Q pb qb keys,liftedFlag S f⟩
  have inP (x) (m:x∈w) : x∈P := (same x).2 (DequeSplit.Mixed.oriented_mem.mp
    (by simpa only [w,oriented_agrees] using m))
  have members (x) (m:x∈Q) : x∈S := List.mem_toFinset.2 (mem_iff_mem_toKeyList.mp ((same x).2 m))
  have mapWord:orientedPreorder H.rightFirst H.input=w.map r :=
    oriented_map Q r f _ (fun x m=>liftedFlag_rank _ (members x m))
  have nodeCount : H.dates=P.num_nodes := by
    rw [H.dates_eq,num_nodes_eq_length_toKeyList,num_nodes_eq_length_toKeyList]
    change ((Q.map r).toKeyList).length=P.toKeyList.length
    rw [SplaySearch.Rank.map_keys,List.length_map,keys]
  have wordLength:w.length=P.num_nodes := by
    rw [show w.length=Q.num_nodes from oriented_length Q f]
    simp only [num_nodes_eq_length_toKeyList,keys]
  let tagged := w.map (fun x=>(SplaySearch.End.left,x))
  have values : tagged.map Prod.snd=w :=by simp [tagged]
  have rankValues : (SplaySearch.Rank.word r tagged).map Prod.snd=w.map r := by
    simp [tagged,SplaySearch.Rank.word,List.map_map,Function.comp_def]
  have available : ∀e∈tagged,e.2∈P.toKeyList :=
    fun e m=>mem_iff_mem_toKeyList.mp (inP e.2 (values ▸ List.mem_map_of_mem (f:=Prod.snd) m))
  have copied:=SplaySearch.Rank.all_visits r P.toKeyList P tagged
    (fun x xm y _ lt=>rank_increasing _ (List.mem_toFinset.2 xm) lt)
    (fun x h=>mem_iff_mem_toKeyList.mp h) available
  rw [visits_untag,rankValues,visits_untag,values] at copied
  have natCap:=pricing H
  rw [native_visits,mapWord,nodeCount] at natCap
  change VisitCost (P.map r) (w.map r)≤C*P.num_nodes at natCap
  rw [copied] at natCap
  change (P.num_nodes:ℝ)≤ splay.sequence_cost P w.get+w.length ∧
    splay.sequence_cost P w.get+w.length≤(C:ℝ)*P.num_nodes
  rw [←rotation_cost_eq_sequence P w pb inP,←Nat.cast_add,←visit_eq]
  constructor
  · have cheap:P.num_nodes≤VisitCost P w := by rw [visit_eq,wordLength];omega
    exact_mod_cast cheap
  · exact_mod_cast natCap

namespace OrientedTransport
theorem enumerates {β : Type} (Q : BinaryTree β) (f : β → Bool) :
    orientedPreorder f Q = DequeSplit.Mixed.oriented Q f :=
  oriented_agrees Q f
abbrev flag (S : Finset α) (f : α → Bool) := liftedFlag S f
theorem flag_rank {S : Finset α} (f : α → Bool) {x : α} (h : x∈S) :
    flag S f (rankOf S x) = f x := liftedFlag_rank f h
omit [LinearOrder α] in
theorem map_word {β : Type} (Q : BinaryTree α) (r : α → β) (f : α → Bool) (g : β → Bool)
    (agree : ∀x∈Q,g (r x)=f x) : orientedPreorder g (Q.map r)=(orientedPreorder f Q).map r :=
  oriented_map Q r f g agree
theorem trace_cost (P : BinaryTree Nat) (w : List Request) (bst : P.IsBST)
    (has : ∀q∈w,q.key∈P) : ((trace P w).map (fun e => e.hits.length)).sum=VisitCost P (w.map Request.key) :=
  trace_visits P w bst has
end OrientedTransport
end
end TraversalReview
#print axioms TraversalReview.mixed_splay_from_native
