import SplayLaminar.SparseRetainedDirections
import SplayLaminar.SparseReceipts
import SplayLaminar.RetainedColorRates

/-! Actual source, fine-label, and disjoint cross-component pair censuses
for an arbitrary retained mask in a possibly larger dictionary. -/
namespace SplayLaminar.Preorder.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (E:PartialExecution)

def maskNames (R:Finset Nat) (c:Nat) (i:Fin E.dates) :=
  if i.val∈E.skeleton.rowsOf R then (E.names i).filter (fun y=>color (E.skeleton.forkNames R) y=c) else ∅
def maskOrigin (R:Finset Nat) (c:Nat) :=
  E.initial.toKeyList.toFinset.filter (fun y=>color (E.skeleton.forkNames R) y=c)
def maskSites (R:Finset Nat) (c:Nat) (f:Nat→Nat) (i:Fin E.dates) := ((E.maskNames R c i).image f).card
def maskRich (R:Finset Nat) (c:Nat) (i:Fin E.dates) := if (E.maskNames R c i).Nonempty then 1 else 0
def maskPaid (R:Finset Nat) (c:Nat) (i:Fin E.dates) := ∑y∈E.maskNames R c i,E.fee (i.val,y)
def maskBudget (R:Finset Nat) (c:Nat) (f:Nat→Nat) (W:Finset (Fin E.dates)) (rates:Execution.ColorRates) :=
  rates.startup*(((E.maskOrigin R c).image f).card+1)+rates.fee*((∑i∈W,E.maskRich R c i)+(∑i∈W,E.maskPaid R c i)+1)+
  ∑i∈W,(E.maskNames R c i).card

def maskSingle (R:Finset Nat) (W:Finset (Fin E.dates)) (f:Nat→Nat) : Prop :=
  ∀i∈W,i.val∈E.skeleton.rowsOf R→∀y∈E.initial.toKeyList.toFinset,f y=f (E.word i)→y=E.word i

theorem mask_mem (pos:0<E.dates) {R:Finset Nat} (closed:E.skeleton.Closed R) {c y:Nat} {i:Fin E.dates} :
    y∈E.maskNames R c i ↔ y∈Retained.RealPath E i ∧ Retained.Live E pos R c i.val y := by
  unfold maskNames
  by_cases keep:i.val∈E.skeleton.rowsOf R
  · simp only [ite_eq_left keep,mem_filter]
    constructor
    · rintro ⟨hit,col⟩
      obtain ⟨tr,component⟩:=E.skeleton.componentHits_mem.1 (List.mem_toFinset.1 hit)
      exact ⟨tr,(Retained.current_live_iff E pos closed keep col tr).2 component⟩
    · rintro ⟨tr,live⟩
      exact ⟨List.mem_toFinset.2 (E.skeleton.componentHits_mem.2 ⟨tr,Retained.live_touch_cell E pos live tr⟩),Retained.color_at E pos live⟩
  · simp only [ite_eq_right keep,notMem_empty,false_iff,not_and]
    exact fun hit live=>keep (Retained.retained_row E pos closed live hit)

theorem mask_active {R:Finset Nat} {c y:Nat} {i:Fin E.dates} (site:y∈E.maskNames R c i) : InComponent E.word i y := by
  unfold maskNames at site
  split at site
  next=>exact (E.skeleton.componentHits_mem.1 (List.mem_toFinset.1 (mem_filter.1 site).1)).2
  next=>simp at site

theorem mask_origin {R:Finset Nat} {c y:Nat} {i:Fin E.dates} (site:y∈E.maskNames R c i) : y∈E.maskOrigin R c := by
  unfold maskNames at site
  split at site
  next=>
    obtain ⟨members,col⟩:=mem_filter.1 site
    have hit:=(E.skeleton.componentHits_mem.1 (List.mem_toFinset.1 members)).1
    exact mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (E.on_initial hit)),col⟩
  next=>simp at site

theorem mask_inputs {R:Finset Nat} {c:Nat} (lo hi:Fin E.dates→Nat) (A W:Finset (Fin E.dates)) (sub:A⊆W)
    (inside:∀i∈A,∀y∈rowHits E.initial E.word i (lo i) (hi i),y∈E.maskNames R c i) :
    (∑i∈A,positive E.initial E.word i (lo i) (hi i))≤∑i∈W,E.maskRich R c i ∧
    (∑i∈A,(localReceipts E.initial E.word i (lo i) (hi i)).card)≤∑i∈W,E.maskPaid R c i ∧
    (∑i∈A,(rowHits E.initial E.word i (lo i) (hi i)).length)≤∑i∈W,(E.maskNames R c i).card := by
  refine ⟨(sum_le_sum ?_).trans (sum_le_sum_of_subset sub),
    (sum_le_sum (fun i im=>E.receipts_le i _ _ _ (inside i im))).trans (sum_le_sum_of_subset sub),
    (sum_le_sum ?_).trans (sum_le_sum_of_subset sub)⟩
  · intro i im
    unfold positive maskRich
    split
    · exact Nat.zero_le _
    next non=>
      obtain ⟨y,seen⟩:=List.exists_mem_of_ne_nil _ non
      rw [ite_eq_left ⟨y,inside i im y seen⟩]
  · intro i im
    have uniq:(rowHits E.initial E.word i (lo i) (hi i)).Nodup := (visited_nodup _ (seq_bst E.initialBST E.word i.castSucc)).filter _
    rw [←List.toFinset_card_of_nodup uniq]
    exact card_le_card (fun y ym=>inside i im y (List.mem_toFinset.1 ym))

theorem mask_color_eq {R:Finset Nat} {c lo hi:Nat} (f:Nat→Nat) (i:Fin E.dates)
    (names:∀y,y∈rowHits E.initial E.word i lo hi ↔ y∈E.maskNames R c i) :
    (colors f (rowHits E.initial E.word i lo hi)).card=E.maskSites R c f i := by
  have eq:(rowHits E.initial E.word i lo hi).toFinset=E.maskNames R c i:=Finset.ext (fun y=>List.mem_toFinset.trans (names y))
  simp only [colors,maskSites,eq]

#print axioms mask_mem
#print axioms mask_inputs
end
end SplayLaminar.Preorder.PartialExecution
