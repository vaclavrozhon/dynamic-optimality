import SplayLaminar.PublicForks
import Mathlib.Tactic

/-! A single order-preserving relabeling is fixed for both original trees
and for all searches. The honest preorder, the number of branching input
nodes and the total number of visited physical nodes are preserved. -/
namespace SplayTraversal.Public
open SplayTree BinaryTree SplayPath SplayLaminar.Preorder SplayTraversal.Physical Finset Classical
noncomputable section

theorem request_names (t : BinaryTree Nat) : (requests t).map Request.key=preorder t := by
  induction t <;> simp_all [requests,preorder]

theorem dates_eq (H : Execution) : H.dates = H.input.num_nodes := by
  have a := congrArg List.length (trace_keys H.initial (requests H.input))
  have b := congrArg List.length (request_names H.input)
  have c := (preorder_perm H.input).length_eq
  simpa only [Execution.dates,Execution.events,BinaryTree.num_nodes_eq_length_toKeyList,List.length_map] using
    (show (trace H.initial (requests H.input)).length=H.input.toKeyList.length from by
      simp only [List.length_map] at a b
      exact a.trans (b.trans c))

theorem true_word (H : Execution) : List.ofFn H.word=preorder H.input := by
  have true_rows : List.ofFn H.word = H.events.map (fun e=>e.request.key) := by
    apply List.ext_getElem
    · rw [List.length_ofFn,List.length_map];rfl
    · intro j h1 h2
      have ok : j<H.dates := by simpa using h1
      simp only [List.getElem_ofFn,List.getElem_map,Execution.word,Execution.row,H.at_eq ok]
      rfl
  rw [true_rows,show H.events.map (fun e=>e.request.key)=(H.events.map Event.request).map Request.key by simp]
  rw [show H.events.map Event.request=requests H.input from trace_keys ..,request_names]

private theorem trace_price (P : BinaryTree Nat) (w : List Request) (bst : P.IsBST)
    (has : ∀q∈w,q.key∈P) :
    ((trace P w).map (fun e=>e.hits.length)).sum=VisitCost P (w.map Request.key) := by
  induction w generalizing P with
  | nil => rfl
  | cons q qs ih =>
    have seen := visited_native bst (has q List.mem_cons_self)
    have more := ih (splay P q.key) (IsBST_splay P q.key bst) (fun v hv=>(key_splay ..).2 (has v (List.mem_cons_of_mem q hv)))
    simpa [trace,List.sum_cons,VisitCost,Event.hits,seen] using
      congrArg (fun n=>(descend P q.key).2.length+1+n) more

theorem visits_native (H : Execution) : (VisitCost H.initial (preorder H.input) : ℝ)=
    splay.sequence_cost H.initial H.word+H.dates := by
  rw [←H.actual_cost]
  have bill : H.rowCost (range H.dates)=((H.events.map (fun e=>e.hits.length)).sum) := by
    unfold Execution.rowCost
    rw [←Fin.sum_univ_eq_sum_range]
    exact (sum_congr rfl (fun i _=>congrArg (fun e:Event=>e.hits.length) (H.at_eq i.isLt))).trans
      (Fin.sum_univ_fun_getElem H.events (fun e=>e.hits.length))
  rw [bill]
  exact_mod_cast (request_names H.input ▸ trace_price H.initial (requests H.input) H.initialBST
    (fun q m=>(H.same q.key).2 (request_in m))).symm

variable {α : Type} [LinearOrder α]

def rankOf (names : Finset α) (x : α) := (names.filter (·<x)).card

theorem rank_increasing (names : Finset α) {x y : α} (xm : x∈names) (lt : x<y) :
    rankOf names x < rankOf names y := by
  apply Finset.card_lt_card
  constructor
  · exact fun v hm=>mem_filter.2 ⟨(mem_filter.1 hm).1,(mem_filter.1 hm).2.trans lt⟩
  · intro sub
    exact (lt_irrefl x) (mem_filter.1 (sub (mem_filter.2 ⟨xm,lt⟩))).2

private theorem rank_bst (P : BinaryTree α) (names : Finset α) (bst : P.IsBST)
    (has : ∀x∈P.toKeyList,x∈names) : (P.map (rankOf names)).IsBST := by
  rw [IsBST_iff_toKeyList_sorted,SplaySearch.Rank.map_keys,List.pairwise_map]
  exact ((IsBST_iff_toKeyList_sorted _).1 bst).imp_of_mem fun xm _ lt=>rank_increasing names (has _ xm) lt

def from_trees (P Q : BinaryTree α) (pb : P.IsBST) (qb : Q.IsBST) (same : P.toKeyList=Q.toKeyList) : Execution where
  input := Q.map (rankOf P.toKeyList.toFinset)
  initial := P.map (rankOf P.toKeyList.toFinset)
  inputBST := rank_bst Q _ qb (fun x xm=>List.mem_toFinset.2 (same.symm ▸ xm))
  initialBST := rank_bst P _ pb (fun x xm=>List.mem_toFinset.2 xm)
  same := by
    intro x
    simp only [mem_iff_mem_toKeyList,SplaySearch.Rank.map_keys]
    rw [same]

theorem original_replay (P Q : BinaryTree α) (pb : P.IsBST) (qb : Q.IsBST) (same : P.toKeyList=Q.toKeyList) :
    let H:=from_trees P Q pb qb same
    H.dates=P.num_nodes ∧ H.allForks.card=(forks Q).length ∧
      List.ofFn H.word=(preorder Q).map (rankOf P.toKeyList.toFinset) ∧
      (VisitCost P (preorder Q) : ℝ)=splay.sequence_cost H.initial H.word+H.dates := by
  dsimp only
  let H:=from_trees P Q pb qb same
  let f:=rankOf P.toKeyList.toFinset
  have size : H.dates=P.num_nodes := by
    rw [dates_eq,BinaryTree.num_nodes_eq_length_toKeyList,BinaryTree.num_nodes_eq_length_toKeyList]
    change ((Q.map f).toKeyList).length=P.toKeyList.length
    rw [SplaySearch.Rank.map_keys,List.length_map,same]
  have shape : H.allForks.card=(forks Q).length := by
    rw [fork_count_native]
    change (forks (Q.map f)).length=(forks Q).length
    rw [mapped_forks,List.length_map]
  have word : List.ofFn H.word=(preorder Q).map f := (true_word H).trans (mapped_preorder f Q)
  refine ⟨size,shape,word,?_⟩
  rw [←visits_native H]
  let w := (preorder Q).map fun x=>(SplaySearch.End.left,x)
  have vals : w.map Prod.snd=preorder Q := by simp [w]
  have copy : (SplaySearch.Rank.word f w).map Prod.snd=(preorder Q).map f := by simp [w,SplaySearch.Rank.word,List.map_map,Function.comp_def]
  have hit : ∀e∈w,e.2∈P.toKeyList := by
    intro e m
    rw [same]
    exact (preorder_perm Q).mem_iff.1 (vals ▸ List.mem_map_of_mem (f:=Prod.snd) m)
  have exactCost:=SplaySearch.Rank.all_visits f P.toKeyList P w
    (fun x xm y _ lt=>rank_increasing _ (List.mem_toFinset.2 xm) lt) (fun x h=>mem_iff_mem_toKeyList.1 h) hit
  rw [visits_untag,copy,visits_untag,vals] at exactCost
  change (VisitCost P (preorder Q) : ℝ)=(VisitCost (P.map f) (preorder (Q.map f)) : ℝ)
  rw [mapped_preorder]
  exact_mod_cast exactCost.symm

/-- Any native fork/size estimate applies directly to two independently
given BSTs, including an empty dictionary, over any linearly ordered keys. -/
theorem bound_from_native (F : Nat→Nat→Nat)
    (bound : ∀H : Execution, 1≤H.dates → splay.sequence_cost H.initial H.word+H.dates ≤ (F H.allForks.card H.dates : ℝ))
    (P Q : BinaryTree α) (pb : P.IsBST) (qb : Q.IsBST) (same : P.toKeyList=Q.toKeyList) :
    VisitCost P (preorder Q)≤F (forks Q).length P.num_nodes := by
  let H:=from_trees P Q pb qb same
  obtain ⟨size,shape,_,cost⟩:=original_replay P Q pb qb same
  change H.dates=P.num_nodes at size
  change H.allForks.card=(forks Q).length at shape
  by_cases pos : 1≤H.dates
  · have cap:=bound H pos
    have realCap := cost.trans_le cap
    change (VisitCost P (preorder Q) : ℝ) ≤ (F H.allForks.card H.dates : ℝ) at realCap
    rw [size,shape] at realCap
    exact_mod_cast realCap
  · have zero : P.toKeyList.length=0 := by
      rw [←BinaryTree.num_nodes_eq_length_toKeyList,←size]
      omega
    have empty : preorder Q=[] := List.length_eq_zero_iff.1 (((preorder_perm Q).length_eq.trans (congrArg List.length same.symm)).trans zero)
    rw [empty];exact Nat.zero_le _

#print axioms original_replay
#print axioms bound_from_native
end
end SplayTraversal.Public
