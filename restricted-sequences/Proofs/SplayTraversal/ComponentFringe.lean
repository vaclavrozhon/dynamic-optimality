import SplayTraversal.ComponentReceipts

/-! The local marked-singles geometry only needs the actual open-component
walls. It does not require that an untouched key is ever queried. -/
namespace SplayTraversal.Fringe
open BinaryTree SplayTree SplayTraversal.Physical SplayOrdinary Finset
noncomputable section

theorem one_active_opposite {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (distinct : Function.Injective w) (i : Fin m)
    (out : w i<lo ∨ hi<w i) (E : Finset Nat)
    (inc : ∀y∈E,lo≤y ∧ y≤hi) (active : ∀y∈E,InComponent w i y)
    (marked : ∀y∈E,Marked T w i lo hi y)
    (seen : ∀y∈E,y∈visited (splaySeq T w i.castSucc) (w i))
    (paired : ∀y∈E,∃q,InComponent w i q ∧ between q y (w i) ∧
      q∈visited (splaySeq T w i.castSucc) (w i) ∧
      Adjacent y q (visited (splaySeq T w i.castSucc) (w i))) : E.card≤1 := by
  classical
  let state:=splaySeq T w i.castSucc
  have tree : state.IsBST:=seq_bst bst w i.castSucc
  apply Finset.card_le_one.mpr
  suffices no : ∀a∈E,∀b∈E,a<b → False by
    intro a ma b mb
    exact le_antisymm (le_of_not_gt (no b mb a ma)) (le_of_not_gt (no a ma b mb))
  intro a ma b mb ab
  have ra:=inc a ma
  have rb:=inc b mb
  rcases out with low|high
  · obtain ⟨u,ui,dir,⟨cert⟩⟩:=marked a ma
    rcases dir with lower|upper
    · obtain ⟨q,aq,opp,hit,adj⟩:=paired b mb
      have ua:=active a ma
      have ux : w u<w i := lt_of_le_of_ne (le_of_not_gt (fun gt=>by have:=ua.2 u ui gt; omega)) (distinct.ne ui.ne)
      have uq:=aq.1 u ui ux
      have xq : q<w i := by unfold between at opp;omega
      have sub:=cert.covers q (visited_mem hit) (.inr ⟨uq,by omega⟩)
      have dp:=depth_in_subtree tree cert.whole sub (by omega)
      have ds:=depth_above tree (show w i<a from by omega) ab (seen a ma) (seen b mb)
      have gap:=adjacent_gap tree adj
      omega
    · exact away_left tree cert (by omega) ab (by omega) (seen a ma) (seen b mb)
  · obtain ⟨u,ui,dir,⟨cert⟩⟩:=marked b mb
    rcases dir with lower|upper
    · exact away_right tree cert (by omega) ab (by omega) (seen a ma) (seen b mb)
    · obtain ⟨q,aq,opp,hit,adj⟩:=paired a ma
      have ub:=active b mb
      have xu : w i<w u := lt_of_le_of_ne (le_of_not_gt (fun lt=>by have:=ub.1 u ui lt;omega)) (distinct.ne ui.ne')
      have qu:=aq.2 u ui xu
      have qx : w i<q := by unfold between at opp;omega
      have sub:=cert.covers q (visited_mem hit) (.inl ⟨by omega,qu⟩)
      have dp:=depth_in_subtree tree cert.whole sub (by omega)
      have ds:=depth_below tree ab (show b<w i from by omega) (seen a ma) (seen b mb)
      have gap:=adjacent_gap tree adj
      omega

/-- The same row invoice as the exhaustive marked-singles theorem, using
only the real in-component classification and the row's crossing receipts. -/
theorem active_marked_singles {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (distinct : Function.Injective w)
    (i : Fin m) (out : w i<lo ∨ hi<w i) (E : Finset Nat)
    (seen : ∀y∈E,y∈hitsIn lo hi (splaySeq T w i.castSucc) (w i))
    (live : ∀y∈E,InComponent w i y) (marked : ∀y∈E,Marked T w i lo hi y)
    (single : ∀y∈E,(y,.single)∈frameTape lo hi (descend (splaySeq T w i.castSucc) (w i)).2)
    (paid : Finset Nat) (fund : ∀y∈E,y∈Gap.receiverSet T w i → y∈paid) :
    E.card≤3+paid.card := by
  classical
  let t:=splaySeq T w i.castSucc
  let xs:=hitsIn lo hi t (w i)
  let U:=E.filter (fun y=>¬Extreme y xs)
  let D:=U.filter (fun y=>y∉paid)
  have ds : D⊆E := (filter_subset _ U).trans (filter_subset _ E)
  have ord:=seq_bst bst w i.castSucc
  have physical:=visited_native ord (seq_member (has i) w i.castSucc)
  have inc (y) (ey : y∈E) : lo≤y ∧ y≤hi := by
    simpa [inRange] using (List.mem_filter.mp (seen y ey)).2
  have inner (y) (dy : y∈D) : ∃q,InComponent w i q ∧ between q y (w i) ∧
      q∈visited t (w i) ∧ Adjacent y q (visited t (w i)) := by
    obtain ⟨uy,unpaid⟩:=mem_filter.mp dy
    obtain ⟨ey,notEnd⟩:=mem_filter.mp uy
    rcases singleton_mates _ (single y ey) with top|⟨q,beyond,mat⟩
    · apply False.elim (notEnd (top_extreme ord out (inc y ey) _))
      rw [physical]
      exact top_append top _
    · have raw:=mates_adj mat
      have qn:=frame_not_source ord (native_adj_hits raw).2
      have adj : Adjacent y q (visited t (w i)) := by
        rw [physical]
        exact adjacent_append raw _
      have opposite : between q y (w i) := by
        by_contra outside
        exact notEnd (mixed_edge_extreme ord out (inc y ey) beyond (by unfold between at *;tauto) qn adj)
      have active : InComponent w i q := by
        by_contra past
        exact unpaid (fund y ey (Gap.receipt_for mat (live y ey) past))
      exact ⟨q,active,opposite,(native_adj_hits adj).2,adj⟩
  have one:=one_active_opposite w bst distinct i out D (fun y d=>inc y (ds d))
    (fun y d=>live y (ds d)) (fun y d=>marked y (ds d))
    (fun y d=>(List.mem_filter.mp (seen y (ds d))).1) inner
  let Z:=E.filter (fun y=>Extreme y xs)
  have two:=extreme_count Z xs (fun y h=>seen y (mem_filter.mp h).1)
    (fun y h=>(mem_filter.mp h).2)
  have tariff : (U.filter (fun y=>y∈paid)).card≤paid.card :=
    card_le_card (fun y h=>(mem_filter.mp h).2)
  have outer:=card_filter_add_card_filter_not (s:=E) (p:=fun y=>Extreme y xs)
  have inside:=card_filter_add_card_filter_not (s:=U) (p:=fun y=>y∈paid)
  change Z.card+U.card=E.card at outer
  change _+D.card=U.card at inside
  omega

#print axioms active_marked_singles
#print axioms one_active_opposite
end
end SplayTraversal.Fringe
