import TraversalPublic.MixedSparseSplaySpecification
import TraversalPublic.MixedSplayBridge
import TraversalPublic.SparseSplayCheck
import SplayLaminar.MixedPartialExecution
import SplayLaminar.SparseGeometricLower

/-! Increasing relabeling preserves the original physical path visits and
bounds the number of reachable ranks by the pruned original dictionary. -/
namespace TraversalReview
open BinaryTree SplayTree SplayPath SplayOrdinary SplayTraversal.Public SplayTraversal.Physical Finset
open SplayTraversal.Sparse (footprint)
open SplayLaminar.Preorder (Event Request trace_keys)
noncomputable section
private abbrev PartialRun := SplayLaminar.Mixed.PartialExecution

private theorem names_word (H : SplayLaminar.Mixed.Execution) :
    List.ofFn H.word=orientedPreorder H.rightFirst H.input := by
  have rows : List.ofFn H.word = H.events.map (fun e=>e.request.key) := by
    apply List.ext_getElem
    · rw [List.length_ofFn,List.length_map];rfl
    · intro j h1 _
      have ok : j<H.dates := by simpa using h1
      simp only [List.getElem_ofFn,List.getElem_map,SplayLaminar.Mixed.Execution.word,
        SplayLaminar.Mixed.Execution.row,H.at_eq ok]
      rfl
  rw [rows,OrientedTransport.enumerates,←SplayLaminar.Mixed.keys,
    show H.events.map (fun e=>e.request.key)=(H.events.map Event.request).map Request.key by simp,
    show H.events.map Event.request = SplayLaminar.Mixed.requests H.rightFirst H.input from trace_keys ..]

private theorem reindex {s t : Nat} (P : BinaryTree Nat) (a : Fin s → Nat) (b : Fin t → Nat)
    (same : s=t) (eq : ∀i,a i = b (i.cast same)) :
    splay.sequence_cost P a=splay.sequence_cost P b := by
  subst t
  have sameWord : a=b := funext (fun i => eq i)
  rw [sameWord]

private theorem native_visits_on_list (E : PartialRun) :
    VisitCost E.initial (List.ofFn E.word)=E.visits := by
  let w:=List.ofFn E.word
  have size : w.length=E.dates:=List.length_ofFn
  have has (x : Nat) (xw : x∈w) : x∈E.initial:=by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.1 xw
    exact E.present i
  have eq:=reindex E.initial w.get E.word size (fun i=>by simp [w];rfl)
  have rows : splay.sequence_cost E.initial E.word+E.dates=(E.visits : ℝ) := by
    rw [seq_cost E.word E.initialBST E.present]
    unfold SplayLaminar.Mixed.PartialExecution.visits
    push_cast
    rfl
  rw [←eq,←rotation_cost_eq_sequence E.initial w E.initialBST has,←size] at rows
  rw [visit_eq]
  exact_mod_cast rows

theorem mixed_sparse_splay_from_native {C : Nat} (positive : 0<C)
    (bill : ∀E : PartialRun,E.visits ≤ C*E.footprint.card) : MixedSparseSplayTraversalBound := by
  refine ⟨C,positive,?_⟩
  intro α inst P Q f pb qb contained
  let D:=P.toKeyList.toFinset
  let r:=rankOf D
  let w:=orientedPreorder f Q
  let src:=SplayTraversal.Sparse.from_trees P Q pb qb contained
  let H:SplayLaminar.Mixed.Execution:=⟨src.skeleton,OrientedTransport.flag D f⟩
  let E:PartialRun:=⟨H,src.initial,src.initialBST,src.contains⟩
  have incl (x : α) (m:x∈w) : x∈P :=
    contained _ (DequeSplit.Mixed.oriented_mem.mp (by simpa only [w,OrientedTransport.enumerates] using m))
  have domain (x : α) (m:x∈P) : x∈D:=List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 m)
  have word : List.ofFn E.word=w.map r := (names_word H).trans
    (OrientedTransport.map_word Q r f _ (fun x xm=>OrientedTransport.flag_rank _ (domain x (contained x xm))))
  have sub : E.footprint⊆(footprint P w).image r:=by
    intro z zm
    obtain ⟨i,_,seen⟩:=mem_biUnion.1 zm
    obtain ⟨j,_,_,hit⟩:=(static_footprint E.word E.initialBST E.present 0 (Fin.last E.dates) z).1
      ⟨i,Nat.zero_le _,i.isLt,List.mem_toFinset.1 seen⟩
    change z ∈ visited (P.map r) (E.word j) at hit
    have request : E.word j∈w.map r := word ▸ List.mem_ofFn.2 ⟨j,rfl⟩
    obtain ⟨x,xw,eq⟩:=List.mem_map.1 request
    rw [←eq,SplayTraversal.Sparse.visited_map D P x pb domain (incl x xw)] at hit
    obtain ⟨y,ym,rfl⟩:=List.mem_map.1 hit
    exact mem_image_of_mem r (mem_biUnion.2 ⟨x,List.mem_toFinset.2 xw,List.mem_toFinset.2 ym⟩)
  have size : E.footprint.card≤(footprint P w).card := (card_le_card sub).trans card_image_le
  have upper := (bill E).trans (Nat.mul_le_mul_left C size)
  rw [←native_visits_on_list E,word] at upper
  let tagged:=w.map (fun x=>(SplaySearch.End.left,x))
  have vals : tagged.map Prod.snd=w:=by simp [tagged]
  have mapped : (SplaySearch.Rank.word r tagged).map Prod.snd=w.map r :=by
    simp [tagged,SplaySearch.Rank.word,List.map_map,Function.comp_def]
  have score:=SplaySearch.Rank.all_visits r P.toKeyList P tagged
    (fun x xm y _ lt=>rank_increasing _ (List.mem_toFinset.2 xm) lt)
    (fun x m=>mem_iff_mem_toKeyList.1 m)
    (fun e em=>mem_iff_mem_toKeyList.1 (incl _ (vals ▸ List.mem_map_of_mem (f:=Prod.snd) em)))
  rw [visits_untag,mapped,visits_untag,vals] at score
  change VisitCost (P.map r) (w.map r) ≤ C*(footprint P w).card at upper
  rw [score] at upper
  have lower := SplayTraversal.Sparse.footprint_le_visits P w pb incl
  change (prunedSize P w : ℝ) ≤ splay.sequence_cost P w.get + w.length ∧
    splay.sequence_cost P w.get + w.length ≤ (C : ℝ) * prunedSize P w
  rw [pruned_size_agrees P pb,←rotation_cost_eq_sequence P w pb incl,←Nat.cast_add,←visit_eq]
  exact ⟨by exact_mod_cast lower,by exact_mod_cast upper⟩

end
end TraversalReview
#print axioms TraversalReview.mixed_sparse_splay_from_native
