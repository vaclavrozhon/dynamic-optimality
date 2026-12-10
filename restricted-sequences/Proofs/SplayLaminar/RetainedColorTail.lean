import SplayLaminar.RetainedColorArms

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (H:Execution)

theorem retained_tail_colors {R:Finset Nat} (closed:H.Closed R) (kept:(H.rowsOf R).Nonempty) {c l h k:Nat}
    (span:H.AtomInterval (H.forkNames R) c l h) (km:k∈H.atomOwners R c)
    (a b:Fin (H.dates+1)) (ab:a≤b) (bk:b.val≤k) (inside:∀i∈during a b,H.InsideOnly R c i)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W) (marked:H.singleOn R W f)
    (t:Nat) (pos:1≤t) : t*(∑i∈during a b,H.fineSites R c f i)≤2*(physicalConstant*H.colorBudget R c f W t) := by
  let z:=(H.row k).key
  let floor:=fun i:Fin (H.dates+1)=>H.lowerTail R c z l i.val
  let top:=fun i:Fin (H.dates+1)=>H.upperTail R c z h i.val
  have time (i:Fin H.dates) (im:i∈during a b) : i.val<k := (during_mem.1 im).2.trans_le bk
  have z0:=request_in (H.row_mem (mem_range.1 (mem_filter.1 (mem_filter.1 km).1).1))
  have zz:l≤z ∧ z≤h:=(span.2 z z0).2 (mem_filter.1 km).2
  let L:=fun i:Fin H.dates=>rowHits H.initial H.word i (floor i.castSucc) z
  let U:=fun i:Fin H.dates=>rowHits H.initial H.word i z (top i.castSucc)
  have lower (i:Fin H.dates) (im:i∈during a b) (y:Nat): y∈L i↔y∈H.coarseNames R c i ∧ y≤z:=by
    rw [H.coarse_mem closed];exact (H.left_tail_hit closed kept span km i (time i im).le).trans and_assoc.symm
  have upper (i:Fin H.dates) (im:i∈during a b) (y:Nat): y∈U i↔y∈H.coarseNames R c i ∧ z≤y:=by
    rw [H.coarse_mem closed];exact (H.right_tail_hit closed kept span km i (time i im).le).trans and_assoc.symm
  have lowOwn (i:Fin H.dates) (im:i∈during a b) (low:floor i.castSucc≤H.word i) (high:H.word i≤z):=
    ((H.tail_min_iff closed kept span km i (time i im)).2 ⟨low,high⟩).1
  have highOwn (i:Fin H.dates) (im:i∈during a b) (low:z≤H.word i) (high:H.word i≤top i.castSucc):=
    (H.tail_max_iff closed kept span km i (time i im)).2 ⟨low,high⟩
  have P:Proper H.initial H.word floor z a b:=by
    refine ⟨H.initialBST,H.all_present,H.word_injective,ab,fun i im=>(H.center_live closed kept span km (time i im).le).1,?_,?_,?_,?_⟩
    · exact fun i im=>H.tail_low_quiet closed kept span km i (time i im) (inside i im)
    · exact fun i im=>H.tail_min_stable closed kept span km i (time i im)
    · exact fun i im low high=>(H.tail_min_data closed kept span km i (time i im) ⟨low,high⟩).1
    · exact fun i im _ y ym=>H.coarse_has closed (((lower i im y).1 ym).1)
  have payL:=H.proper_fine closed span P (H.tail_lower_increases ..) zz.2 f mono W AW marked
    (fun i im low high=>(mem_filter.1 (lowOwn i im low high)).1) (fun i im y ym=>((lower i im y).1 ym).1) t pos
  have payU:=H.max_fine (top:=top) closed span ab zz.1 zz.2 (fun i=>H.tail_upper_decreases ..)
    (fun i im=>(H.center_live closed kept span km (time i im).le).2) (fun i im=>H.tail_high_quiet closed kept span km i (time i im) (inside i im))
    (fun i im=>H.tail_max_stable closed kept span km i (time i im))
    (fun i im low high=>⟨(H.tail_max_data closed kept span km i (time i im) ⟨low,high⟩).1,
      Nat.zero_lt_of_lt (highOwn i im low high).2⟩)
    f mono W AW marked (fun i im low high=>(mem_filter.1 (highOwn i im low high).1).1)
    (fun i im y ym=>((upper i im y).1 ym).1) t pos
  have each (i:Fin H.dates) (im:i∈during a b) : H.fineSites R c f i≤(colors f (L i)).card+(colors f (U i)).card:=by
    apply (card_le_card (t:=colors f (L i)∪colors f (U i)) ?_).trans (card_union_le ..)
    intro a am
    obtain ⟨y,ym,eq⟩:=mem_image.1 am
    rcases le_total y z with low|high
    · exact mem_union_left _ (mem_image.2 ⟨y,List.mem_toFinset.2 ((lower i im y).2 ⟨ym,low⟩),eq⟩)
    · exact mem_union_right _ (mem_image.2 ⟨y,List.mem_toFinset.2 ((upper i im y).2 ⟨ym,high⟩),eq⟩)
  have invoice:=Nat.mul_le_mul_left t (sum_le_sum each)
  rw [sum_add_distrib,Nat.mul_add] at invoice
  change t*(∑i∈during a b,(colors f (L i)).card)≤_ at payL
  change t*(∑i∈during a b,(colors f (U i)).card)≤_ at payU
  omega

#print axioms retained_tail_colors
end
end SplayLaminar.Preorder.Execution
