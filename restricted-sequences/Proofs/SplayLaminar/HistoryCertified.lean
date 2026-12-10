module
public import SplayLaminar.Avoid231
public import SplayLaminar.Native
public import SplayTraversal.Historical
import all Solution.Ackermann
import Mathlib.Tactic

/-! Remove the historical-frame premise of the real-dictionary Splay
traversal reduction, using the native row ledger for the exact preorder. -/
@[expose] public section
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset Classical Solution.Ackermann
noncomputable section
variable (H : Execution)

theorem old_earlier (i : Fin H.dates) (x : Nat) : H.old i.val x ↔ earlier H.word i x := by
  constructor
  · rintro ⟨u,ui,key⟩
    exact ⟨⟨u,ui.trans i.isLt⟩,ui,key⟩
  · rintro ⟨u,ui,key⟩
    exact ⟨u.val,ui,key⟩

theorem native_history_count : H.historical H.allRows=(∑i : Fin H.dates,(historyKeys H.initial H.word i).length) := by
  unfold historical allRows
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [frames,historyKeys,← H.state_agrees i,H.old_earlier i,word]

theorem initial_population_le : H.initial.num_nodes≤H.dates := by
  have unique : H.initial.toKeyList.Nodup :=
    ((IsBST_iff_toKeyList_sorted _).mp H.initialBST).imp (fun h=>Nat.ne_of_lt h)
  have sub : H.initial.toKeyList.toFinset ⊆ (range H.dates).image (fun i=>(H.row i).key) := by
    intro z zm
    have init:=mem_iff_mem_toKeyList.mpr (List.mem_toFinset.mp zm)
    obtain ⟨i,im,e⟩:=H.query_date ((H.same _).1 init)
    exact mem_image.mpr ⟨i,mem_range.mpr im,e⟩
  rw [num_nodes_eq_length_toKeyList,←List.toFinset_card_of_nodup unique]
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

theorem certified_history : H.historical H.allRows≤7*H.dates := by
  have has (i : Fin H.dates) : H.word i∈H.initial :=
    (H.same _).2 (request_in (H.row_mem i.isLt))
  rw [H.native_history_count]
  have bill:=historical_linear H.word H.initialBST has H.avoids231 H.word_injective
  have cap:=H.initial_population_le
  omega

theorem full_after_history (a b : Nat) (positive : 1≤H.dates)
    (singleRange : H.fullScene.Primitive b)
    (expansion : H.rowCost H.allRows≤2^a*(H.dates+H.dates+H.historical H.allRows+H.fullScene.account.cost)) :
    splay.sequence_cost H.initial H.word+H.dates≤
      (2^((2*a+4*b+43)*alpha0 (2*H.allForks.card+1))*H.dates : Nat) := by
  have old := H.certified_history
  exact H.native_full a b 3 positive singleRange (by omega) expansion

#print axioms certified_history
#print axioms full_after_history
end
end SplayLaminar.Preorder.Execution
