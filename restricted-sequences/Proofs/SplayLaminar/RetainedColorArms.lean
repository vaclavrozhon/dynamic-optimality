import SplayLaminar.RetainedColorBudget
import SplayLaminar.PacketMaxCertified

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (H:Execution)

theorem max_fine {R:Finset Nat} (closed:H.Closed R) {c l h low:Nat} (span:H.AtomInterval (H.forkNames R) c l h)
    {top:Fin (H.dates+1)→Nat} {a b:Fin (H.dates+1)} (ab:a≤b) (floor:l≤low) (floorCap:low≤h) (topCap:∀i,top i≤h)
    (valid:∀i∈during a b,low≤top i.castSucc)
    (quiet:∀i∈during a b,top i.castSucc<H.word i→ rowHits H.initial H.word i low (top i.castSucc)=[])
    (stable:∀i∈during a b,(H.word i<low∨top i.castSucc<H.word i)→top i.succ=top i.castSucc)
    (moves:∀i∈during a b,low≤H.word i→H.word i≤top i.castSucc→top i.succ=H.word i-1 ∧ 0<H.word i)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W) (marked:H.singleOn R W f)
    (own:∀i∈during a b,low≤H.word i→H.word i≤top i.castSucc→i.val∈H.rowsOf R)
    (into:∀i∈during a b,∀y∈rowHits H.initial H.word i low (top i.castSucc),y∈H.coarseNames R c i) (t:Nat) (pos:1≤t) :
    t*(∑i∈during a b,(colors f (rowHits H.initial H.word i low (top i.castSucc))).card)≤physicalConstant*H.colorBudget R c f W t := by
  let N:=H.initial.toKeyList.sum+h
  have bound (y:Nat) (mem:y∈H.initial) : y≤N:=(List.single_le_sum (fun j _=>Nat.zero_le j) y (mem_iff_mem_toKeyList.1 mem)).trans (Nat.le_add_right ..)
  have hn:h≤N:=Nat.le_add_left ..
  have eligible:=fun (y:Nat) (member:y∈(clip low (top a) (splaySeq H.initial H.word a)).inorder)=>H.original_in_clip span floor (topCap a) a member
  have raw:=Mirror.max_cubic H.initialBST H.all_present H.word_injective bound low top (floorCap.trans hn) (fun i=>(topCap i).trans hn)
    a b ab valid (fun i im _ y ym=>H.coarse_has closed (into i im y ym)) quiet stable moves
    (fun i im _ _ y ym=>H.coarse_has closed (into i im y ym)) f mono
    (fun i im lx xh y ym=>marked i (AW im) (own i im lx xh) y (mem_filter.1 (eligible y ym)).1) t pos
  have palette: (Packet.palette (clip low (top a) (splaySeq H.initial H.word a)) f).card≤((H.originalAtom R c).image f).card:=by
    apply card_le_card
    intro z zm
    obtain ⟨y,ym,eq⟩:=List.mem_map.1 (List.mem_toFinset.1 zm)
    exact mem_image.2 ⟨y,eligible y ym,eq⟩
  obtain ⟨q,p,v⟩:=H.colored_inputs (fun _=>low) _ _ W AW into
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right palette 1))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add q p) 1))) v))

theorem inner_color_eq {R:Finset Nat} {c:Nat} (f:Nat→Nat) (i:Fin H.dates) (lo hi:Nat)
    (exactly:∀y,y∈rowHits H.initial H.word i lo hi↔ y∈H.coarseNames R c i) :
    (colors f (rowHits H.initial H.word i lo hi)).card=H.fineSites R c f i:=by
  have eq:(rowHits H.initial H.word i lo hi).toFinset=H.coarseNames R c i:=Finset.ext (fun y=>List.mem_toFinset.trans (exactly y))
  simp only [colors,fineSites,eq]

theorem retained_right_colors {R:Finset Nat} (closed:H.Closed R) (kept:(H.rowsOf R).Nonempty) {c l h u s:Nat}
    (span:H.AtomInterval (H.forkNames R) c l h) (endpt:H.RightWitness R c u) (start:s∈H.atomOwners R c)
    (a b:Fin (H.dates+1)) (ab:a≤b) (sa:s≤a.val) (bu:b.val≤u+1)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W) (marked:H.singleOn R W f)
    (t:Nat) (pos:1≤t) : t*(∑i∈during a b,H.fineSites R c f i)≤physicalConstant*H.colorBudget R c f W t := by
  let floor:=fun a:Fin (H.dates+1)=>H.risingCut R c l a.val
  have time (i:Fin H.dates) (im:i∈during a b) : i.val≤u := Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have names (i:Fin H.dates) (im:i∈during a b) (y:Nat) : y∈rowHits H.initial H.word i (floor i.castSucc) h↔y∈H.coarseNames R c i :=
    (H.proper_range_hit closed kept span endpt i (time i im)).trans (H.coarse_mem closed).symm
  have own (i:Fin H.dates) (im:i∈during a b) : i.val∈H.atomOwners R c ↔ floor i.castSucc≤H.word i ∧ H.word i≤h :=H.proper_own_iff closed kept span endpt i (time i im)
  have P:Proper H.initial H.word floor h a b:=by
    refine ⟨H.initialBST,H.all_present,H.word_injective,ab,fun i im=>H.cut_active closed kept span endpt (time i im),?_,?_,?_,?_⟩
    · exact fun i im=>H.proper_outside_left closed kept span endpt start i (sa.trans (during_mem.1 im).1) (time i im)
    · intro i im outside
      have no:i.val∉H.atomOwners R c:=fun yes=>by have h:=(own i im).1 yes;omega
      exact (H.rising_succ ..).trans (ite_eq_right no)
    · intro i im low high
      exact (H.rising_succ ..).trans ((ite_eq_left ((own i im).2 ⟨low,high⟩)).trans (max_eq_right (low.trans (Nat.le_succ _))))
    · exact fun i im _ y ym=>H.coarse_has closed ((names i im y).1 ym)
  have physical:=H.proper_fine closed span P (H.base_le_cut ..) le_rfl f mono W AW marked
    (fun i im lx xh=>(mem_filter.1 ((own i im).2 ⟨lx,xh⟩)).1) (fun i im y ym=>(names i im y).1 ym) t pos
  rwa [sum_congr rfl (fun i im=>H.inner_color_eq f i _ _ (names i im))] at physical

theorem retained_left_colors {R:Finset Nat} (closed:H.Closed R) (kept:(H.rowsOf R).Nonempty) {c l h u s:Nat}
    (span:H.AtomInterval (H.forkNames R) c l h) (endpt:H.LeftWitness R c u) (start:s∈H.atomOwners R c)
    (a b:Fin (H.dates+1)) (ab:a≤b) (sa:s≤a.val) (bu:b.val≤u+1)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W) (marked:H.singleOn R W f)
    (t:Nat) (pos:1≤t) : t*(∑i∈during a b,H.fineSites R c f i)≤physicalConstant*H.colorBudget R c f W t := by
  let top:=fun a:Fin (H.dates+1)=>H.fallingCut R c h a.val
  have time (i:Fin H.dates) (im:i∈during a b) : i.val≤u := Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have names (i:Fin H.dates) (im:i∈during a b) (y:Nat) : y∈rowHits H.initial H.word i l (top i.castSucc)↔y∈H.coarseNames R c i :=
    (H.left_range_hit closed kept span endpt i (time i im)).trans (H.coarse_mem closed).symm
  have own (i:Fin H.dates) (im:i∈during a b) : i.val∈H.atomOwners R c ↔ l≤H.word i ∧ H.word i≤top i.castSucc :=H.left_own_iff closed kept span endpt i (time i im)
  have physical:=H.max_fine (top:=top) closed span ab le_rfl span.1 (fun i=>H.cut_le_high ..)
    (fun i im=>H.left_cut_active closed kept span endpt (time i im))
    (fun i im=>H.proper_outside_right closed kept span endpt start i (sa.trans (during_mem.1 im).1) (time i im))
    (fun i im outside=>(H.falling_succ ..).trans (ite_eq_right (fun yes=>by have h:=(own i im).1 yes;omega)))
    (fun i im lx xh=>by
      have yes:=(own i im).2 ⟨lx,xh⟩
      obtain ⟨v,_,vm⟩:=(H.next_left closed endpt yes (time i im)).1
      have lt:v<H.word i:=lt_of_IsBST_left _ _ _ (subtree_ordered (request_branch (H.row_mem i.isLt)) H.inputBST) vm
      exact ⟨(H.falling_succ ..).trans ((ite_eq_left yes).trans (min_eq_right ((Nat.sub_le ..).trans xh))),Nat.zero_lt_of_lt lt⟩)
    f mono W AW marked (fun i im lx xh=>(mem_filter.1 ((own i im).2 ⟨lx,xh⟩)).1) (fun i im y ym=>(names i im y).1 ym) t pos
  rwa [sum_congr rfl (fun i im=>H.inner_color_eq f i _ _ (names i im))] at physical

#print axioms retained_right_colors
#print axioms retained_left_colors
end
end SplayLaminar.Preorder.Execution
