import SplayLaminar.RetainedColorSites

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (H:Execution)

def fineSites (R:Finset Nat) (c:Nat) (f:Nat→Nat) (i:Fin H.dates) := ((H.coarseNames R c i).image f).card

def rich (R:Finset Nat) (c:Nat) (i:Fin H.dates) := if (H.coarseNames R c i).Nonempty then 1 else 0

def partnersAt (R:Finset Nat) (c:Nat) (i:Fin H.dates) := ∑y∈H.coarseNames R c i,H.physicalFee (i.val,y)

def colorBudget (R:Finset Nat) (c:Nat) (f:Nat→Nat) (W:Finset (Fin H.dates)) (t:Nat) :=
  t^4*(((H.originalAtom R c).image f).card+1)+t^2*((∑i∈W,H.rich R c i)+(∑i∈W,H.partnersAt R c i)+1)+
    ∑i∈W,(H.coarseNames R c i).card

def singleOn (R:Finset Nat) (W:Finset (Fin H.dates)) (f:Nat→Nat) : Prop :=
  ∀i∈W,i.val∈H.rowsOf R→∀y∈H.allNames,f y=f (H.word i)→y=H.word i

theorem single_of_marked (R:Finset Nat) (W:Finset (Fin H.dates)) : H.singleOn R W (color R) := by
  intro i _ im y _ eq
  have name : H.word i∈R:=(mem_filter.1 im).2
  rcases lt_trichotomy y (H.word i) with lt|same|gt
  · exact ((color_strict lt (.inr name)).ne eq).elim
  · exact same
  · exact ((color_strict gt (.inl name)).ne eq.symm).elim

theorem original_in_clip {R:Finset Nat} {c l h lo hi:Nat} (span:H.AtomInterval (H.forkNames R) c l h)
    (low:l≤lo) (high:hi≤h) (a:Fin (H.dates+1)) {y:Nat}
    (inside:y∈(clip lo hi (splaySeq H.initial H.word a)).inorder) : y∈H.originalAtom R c := by
  rw [clip_filter _ (seq_bst H.initialBST H.word _),seq_keys] at inside
  obtain ⟨old,range⟩:=List.mem_filter.1 inside
  have real:= (H.same y).1 (mem_iff_mem_toKeyList.2 old)
  have limits:lo≤y ∧ y≤hi:=by simpa [inRange] using range
  exact mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 real),(span.2 y real).1 ⟨low.trans limits.1,limits.2.trans high⟩⟩

theorem colored_inputs {R:Finset Nat} {c:Nat} (lo hi:Fin H.dates→Nat) (A W:Finset (Fin H.dates)) (AW:A⊆W)
    (into:∀i∈A,∀y∈rowHits H.initial H.word i (lo i) (hi i),y∈H.coarseNames R c i) :
    (∑i∈A,positive H.initial H.word i (lo i) (hi i))≤(∑i∈W,H.rich R c i) ∧
    (∑i∈A,((rowHits H.initial H.word i (lo i) (hi i)).toFinset∩Gap.receiverSet H.initial H.word i).card)≤(∑i∈W,H.partnersAt R c i) ∧
    (∑i∈A,(rowHits H.initial H.word i (lo i) (hi i)).length)≤(∑i∈W,(H.coarseNames R c i).card) := by
  refine ⟨(sum_le_sum ?_).trans (sum_le_sum_of_subset AW),
    (sum_le_sum (fun i im=>H.fine_receipt_count i _ _ _ (into i im))).trans (sum_le_sum_of_subset AW),
    (sum_le_sum ?_).trans (sum_le_sum_of_subset AW)⟩
  · intro i im
    unfold positive rich
    split
    · exact Nat.zero_le _
    next non=>
      obtain ⟨y,seen⟩:=List.exists_mem_of_ne_nil _ non
      rw [ite_eq_left ⟨y,into i im y seen⟩]
  · intro i im
    have unique: (rowHits H.initial H.word i (lo i) (hi i)).Nodup :=
      (visited_nodup _ (seq_bst H.initialBST H.word i.castSucc)).filter _
    rw [←List.toFinset_card_of_nodup unique]
    exact card_le_card (fun y ym=>into i im y (List.mem_toFinset.1 ym))

theorem proper_fine {R:Finset Nat} (closed:H.Closed R) {c l h hi:Nat} (span:H.AtomInterval (H.forkNames R) c l h)
    {lo:Fin (H.dates+1)→Nat} {a b:Fin (H.dates+1)} (P:Proper H.initial H.word lo hi a b)
    (low:l≤lo a) (high:hi≤h) (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W)
    (marked:H.singleOn R W f) (own:∀i∈during a b,lo i.castSucc≤H.word i→H.word i≤hi→i.val∈H.rowsOf R)
    (into:∀i∈during a b,∀y∈rowHits H.initial H.word i (lo i.castSucc) hi,y∈H.coarseNames R c i) (t:Nat) (pos:1≤t) :
    t*(∑i∈during a b,(colors f (rowHits H.initial H.word i (lo i.castSucc) hi)).card)≤physicalConstant*H.colorBudget R c f W t := by
  have eligible:=fun (y:Nat) (member:y∈(clip (lo a) hi (splaySeq H.initial H.word a)).inorder)=>H.original_in_clip span low high a member
  have raw:=P.cubic (fun i im _ _ y ym=>H.coarse_has closed (into i im y ym)) f mono
    (fun i im lx xh y ym=>marked i (AW im) (own i im lx xh) y (mem_filter.1 (eligible y ym)).1) t pos
  have palette: (Packet.palette (clip (lo a) hi (splaySeq H.initial H.word a)) f).card≤((H.originalAtom R c).image f).card:=by
    apply card_le_card
    intro z zm
    obtain ⟨y,ym,eq⟩:=List.mem_map.1 (List.mem_toFinset.1 zm)
    exact mem_image.2 ⟨y,eligible y ym,eq⟩
  obtain ⟨q,p,v⟩:=H.colored_inputs _ (fun _=>hi) _ W AW into
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right palette 1))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add q p) 1))) v))

#print axioms proper_fine
end
end SplayLaminar.Preorder.Execution
