import SplayLaminar.PacketCertified
import SplayLaminar.AtomPhases
import SplayLaminar.SparseSkeleton

/-! Literal names and receipts for a colored interval in an ancestor-closed
set of source rows. A time window may start strictly after the tree root. -/
namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (H:Execution)

def coarseNames (R:Finset Nat) (c:Nat) (i:Fin H.dates) :=
  if i.val∈H.rowsOf R then (H.freshNames i.val).filter (fun y=>color (H.forkNames R) y=c) else ∅

def originalAtom (R:Finset Nat) (c:Nat) := H.allNames.filter (fun y=>color (H.forkNames R) y=c)

theorem coarse_mem {R:Finset Nat} (closed:H.Closed R) {i:Fin H.dates} {c y:Nat} :
    y∈H.coarseNames R c i ↔ y∈(H.atDate i.val).hits ∧ H.Alive R c i.val y := by
  unfold coarseNames
  split
  next kept =>
    rw [mem_filter]
    constructor
    · rintro ⟨fresh,col⟩
      have visit:=((H.mem_fresh i.isLt).1 fresh).1
      exact ⟨visit,(H.current_atom closed kept col visit).2 fresh⟩
    · rintro ⟨visit,live⟩
      exact ⟨(H.mem_fresh i.isLt).2 ⟨visit,(H.fresh_iff i.isLt visit).1 (H.live_fresh live)⟩,live.1⟩
  next omitted=>
    simp only [notMem_empty,false_iff,not_and]
    exact fun visit live=>omitted (H.retained_touch closed live visit)

theorem coarse_has {R:Finset Nat} (closed:H.Closed R) {i:Fin H.dates} {c y:Nat}
    (site:y∈H.coarseNames R c i) : InComponent H.word i y := by
  obtain ⟨hit,live⟩:=(H.coarse_mem closed).1 site
  exact H.subtree_in_component i ((H.fresh_iff i.isLt hit).1 (H.live_fresh live))

theorem coarse_inside {R:Finset Nat} (closed:H.Closed R) {i:Fin H.dates} {c y:Nat}
    (site:y∈H.coarseNames R c i) : y∈H.originalAtom R c := by
  obtain ⟨hit,live⟩:=(H.coarse_mem closed).1 site
  exact mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (H.on_input i.isLt hit)),live.1⟩

private theorem paid_mate (mark:Nat→Bool) (fs:List (Frame Nat)) {y:Nat}
    (site:y∈Gap.crossingNames mark fs) : ∃q,mark q=false ∧ Mates fs y q := by
  induction fs using List.twoStepInduction with
  | nil|singleton=>simp [Gap.crossingNames] at site
  | cons_cons a b fs ih=>
    by_cases same:mark a.key=mark b.key
    · obtain ⟨q,off,pair⟩:=ih (by simpa only [Gap.crossingNames,ite_eq_left_iff,if_pos same] using site)
      exact ⟨q,off,.later a b pair⟩
    · have whereY:=List.mem_cons.1 (by simpa only [Gap.crossingNames,if_neg same] using site)
      rcases whereY with first|later
      · cases onA:mark a.key with
        | false=>
          have eq:y=b.key:=by simpa only [onA,Bool.false_eq_true,if_false] using first
          exact ⟨a.key,onA,eq ▸ .flip a b fs⟩
        | true=>
          have onB:mark b.key=false:=by cases e:mark b.key <;> simp_all
          have eq:y=a.key:=by simpa only [onA,if_true] using first
          exact ⟨b.key,onB,eq ▸ .this a b fs⟩
      · obtain ⟨q,off,pair⟩:=ih later
        exact ⟨q,off,.later a b pair⟩

private theorem mate_target {fs:List (Frame Nat)} {y q:Nat} (pair:Mates fs y q) : q∈fs.map Frame.key := by
  induction pair with
  | this f g fs=>simp
  | flip f g fs=>simp
  | later f g _ ih=>simp [ih]

theorem fine_receipt (i:Fin H.dates) {y:Nat} (site:y∈Gap.receiverSet H.initial H.word i) :
    1≤H.physicalFee (i.val,y) := by
  obtain ⟨q,off,pair⟩:=paid_mate _ _ (List.mem_toFinset.1 site)
  have actual:q∈H.frames i.val:=by
    unfold frames
    rw [H.state_agrees i]
    exact mate_target pair
  have hit:=H.frame_hit i.isLt actual
  have old:H.old i.val q:=by
    by_contra new
    have present:=H.subtree_in_component i ((H.fresh_iff i.isLt hit).1 new)
    change decide (InComponent H.word i q)=false at off
    simp [present] at off
  unfold physicalFee frames
  rw [H.state_agrees i]
  exact mates_fee pair _ (decide_eq_true old)

theorem fine_receipt_count (i:Fin H.dates) (lo hi:Nat) (A:Finset Nat)
    (within:∀y∈rowHits H.initial H.word i lo hi,y∈A) :
    ((rowHits H.initial H.word i lo hi).toFinset∩Gap.receiverSet H.initial H.word i).card ≤
      ∑y∈A,H.physicalFee (i.val,y) := by
  let B:=(rowHits H.initial H.word i lo hi).toFinset∩Gap.receiverSet H.initial H.word i
  have sub:B⊆A:=fun _ hit=>within _ (List.mem_toFinset.1 (mem_inter.1 hit).1)
  calc
    B.card=∑_∈B,1:=by simp
    _≤∑y∈B,H.physicalFee (i.val,y):=sum_le_sum (fun y hit=>H.fine_receipt i (mem_inter.1 hit).2)
    _≤_:=sum_le_sum_of_subset sub

#print axioms fine_receipt_count
end
end SplayLaminar.Preorder.Execution
