import SplayLaminar.RetainedColorTime
import SplayLaminar.RetainedColorPool

/-! Physical colored incidence estimate for any consecutive piece of the real
word, even when its endpoints fall in the middle of a proper arm. -/
namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open SplayLaminar.Packet
noncomputable section
variable (H:Execution)

theorem after_first_colors {R:Finset Nat} (closed:H.Closed R) (kept:(H.rowsOf R).Nonempty) {c l h:Nat}
    (span:H.AtomInterval (H.forkNames R) c l h) (s k:Fin H.dates)
    (start:s.val∈H.atomOwners R c) (last:k.val∈H.atomOwners R c) (sk:s ≤ k)
    (A B:Fin (H.dates+1)) (f:Nat → Nat) (mono:Monotone f) (marked:H.singleOn R (during A B) f) (t:Nat) (pos:1 ≤ t) :
    t*periodSum (H.fineSites R c f) (during A B) s.castSucc k.castSucc ≤ 3*(physicalConstant*H.colorBudget R c f (during A B) t) := by
  let dates:=during s.castSucc k.castSucc
  let bad:=dates.filter (fun i=>¬H.InsideOnly R c i)
  let W:=during A B
  let sites:=H.fineSites R c f
  let price:=physicalConstant*H.colorBudget R c f W t
  have tail (a:Fin (H.dates+1)) (inner:∀i∈during a k.castSucc,H.InsideOnly R c i):t*periodSum sites W a k.castSucc ≤ 2*price:=by
    apply clipped_period
    intro a' b' ab' aa' b'k within
    exact H.retained_tail_colors closed kept span last a' b' ab' b'k (fun i im=>inner i (during_mem.2
      ⟨(show a.val ≤ a'.val from aa').trans (during_mem.1 im).1,(during_mem.1 im).2.trans_le b'k⟩)) f mono W within marked t pos
  by_cases non:bad.Nonempty
  · let u:=bad.max' non
    obtain ⟨when,off⟩:=mem_filter.1 (bad.max'_mem non)
    obtain ⟨su,uk⟩:=during_mem.1 when
    change s.val ≤ u.val at su
    change u.val < k.val at uk
    have external:H.RightWitness R c u.val∨H.LeftWitness R c u.val:=by
      unfold InsideOnly at off
      push Not at off
      obtain ⟨y,hit,live,other⟩:=off
      rcases lt_or_gt_of_ne other with lower|higher
      · exact .inr ⟨⟨y,live,hit⟩,lower⟩
      · exact .inl ⟨⟨y,live,hit⟩,higher⟩
    have first:t*periodSum sites W s.castSucc u.succ ≤ price:=by
      apply clipped_period
      intro a' b' ordered startAt stopAt within
      rcases external with right|left
      · exact H.retained_right_colors closed kept span right start a' b' ordered startAt stopAt f mono W within marked t pos
      · exact H.retained_left_colors closed kept span left start a' b' ordered startAt stopAt f mono W within marked t pos
    have rest:=tail u.succ (fun i im=>by
      by_contra wrong
      obtain ⟨ui,ik⟩:=during_mem.1 im
      change u.val+1 ≤ i.val at ui
      exact (not_le_of_gt (show u  <  i from ui)) (bad.le_max' i (mem_filter.2 ⟨during_mem.2 ⟨su.trans ((Nat.le_succ _).trans ui),ik⟩,wrong⟩)))
    change t*periodSum sites W s.castSucc k.castSucc ≤ 3*price
    rw [period_cut sites W (show s.castSucc ≤ u.succ from su.trans (Nat.le_succ _)) (show u.succ ≤ k.castSucc from uk),Nat.mul_add]
    omega
  · have all (i:Fin H.dates) (im:i∈dates):H.InsideOnly R c i:=by
      by_contra wrong
      exact non ⟨i,mem_filter.2 ⟨im,wrong⟩⟩
    have lastOnly:=tail s.castSucc all
    change t*periodSum sites W s.castSucc k.castSucc ≤ 3*price
    omega

def retainedColorConstant := 3*physicalConstant+17

theorem atom_color_window {R:Finset Nat} (closed:H.Closed R) (c:Nat) (A B:Fin (H.dates+1))
    (f:Nat → Nat) (mono:Monotone f) (marked:H.singleOn R (during A B) f) (t:Nat) (pos:1 ≤ t) :
    t*(∑i∈during A B,H.fineSites R c f i) ≤ retainedColorConstant*H.colorBudget R c f (during A B) t := by
  let O:=H.atomOwners R c
  let W:=during A B
  let sites:=H.fineSites R c f
  let price:=H.colorBudget R c f W t
  have vanished (i:Fin H.dates) (old:∀v∈O,v  <  i.val):sites i=0:=by
    have delay:=H.true_atom_zero closed i old
    have eq:(H.coarseNames R c i).card=H.trueAtomVisits R c i:=by
      unfold coarseNames trueAtomVisits
      split  <;> simp
    have empty: H.coarseNames R c i=∅:=card_eq_zero.1 (eq.trans delay)
    simp [sites,fineSites,empty]
  by_cases non:O.Nonempty
  · let s:Fin H.dates:=⟨O.min' non,mem_range.1 (mem_filter.1 (mem_filter.1 (O.min'_mem non)).1).1⟩
    let k:Fin H.dates:=⟨O.max' non,mem_range.1 (mem_filter.1 (mem_filter.1 (O.max'_mem non)).1).1⟩
    have sm:s.val∈O:=O.min'_mem non
    have km:k.val∈O:=O.max'_mem non
    have sk:s ≤ k:=O.min'_le _ km
    have kept:(H.rowsOf R).Nonempty:=⟨_,(mem_filter.1 sm).1⟩
    have population:0 < H.atomSize (H.forkNames R) c:=by
      apply card_pos.2
      exact ⟨(H.row s.val).key,mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (request_in (H.row_mem s.isLt))),(mem_filter.1 sm).2⟩⟩
    obtain ⟨l,h,span⟩:=H.atom_range population
    have before:t*periodSum sites W 0 s.castSucc ≤ 16*price:=by
      apply clipped_period
      intro a' b' ordered _ stopAt within
      exact H.retained_first_colors closed kept span a' b' ordered (fun u um=>(show b'.val ≤ s.val from stopAt).trans (O.min'_le _ um)) f mono W within t pos
    have proper:=H.after_first_colors closed kept span s k sm km sk A B f mono marked t pos
    change t*periodSum sites W s.castSucc k.castSucc ≤ 3*(physicalConstant*price) at proper
    have center:t*sites k ≤ price:=by
      have enough:sites k ≤ ((H.originalAtom R c).image f).card:=card_le_card (image_subset_image (fun _ ym=>H.coarse_inside closed ym))
      have high:t ≤ t^4:=by simpa using (Nat.pow_le_pow_right pos (show 1 ≤ 4 by decide))
      have power:=Nat.mul_le_mul high (enough.trans (Nat.le_succ _))
      exact power.trans (by dsimp [price,colorBudget];omega)
    have all:=Nat.mul_le_mul_left t (prefix_bill sites W k (fun i ki=>vanished i (fun v vm=>(O.le_max' v vm).trans_lt ki)))
    rw [period_cut sites W (a:=0) (b:=s.castSucc) (c:=k.castSucc) (Fin.zero_le _) (by exact sk),Nat.mul_add,Nat.mul_add] at all
    change t*(∑i∈W,sites i) ≤ retainedColorConstant*price
    unfold retainedColorConstant
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  · have zero (i:Fin H.dates):H.fineSites R c f i=0:=vanished i (fun v vm=>False.elim (non ⟨v,vm⟩))
    simp only [zero,sum_const_zero,Nat.mul_zero,Nat.zero_le]

#print axioms atom_color_window
end
end SplayLaminar.Preorder.Execution
