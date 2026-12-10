import SplayTraversal.DateFirmLedger

/-! Two firm names on one search have distinct old dates: their
literal rooted subtrees both contain the source, hence they nest. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem containing {T A B : BinaryTree Nat} {x : Nat} (bst : T.IsBST)
    (a : WholeSubtree A T) (b : WholeSubtree B T) (xa : x∈A) (xb : x∈B) :
    WholeSubtree A B ∨ WholeSubtree B A := by
  induction a generalizing B with
  | root=>exact .inr b
  | @left k l r sub ih =>
    cases b with
    | root=>exact .inl (.left sub)
    | left inner=>exact ih (IsBST_left_of_IsBST bst) inner xb
    | right inner=>
      have smaller:=lt_of_IsBST_left _ _ _ bst (sub.key_mem xa)
      have larger:=gt_of_IsBST_right _ _ _ bst (inner.key_mem xb)
      omega
  | @right k l r sub ih =>
    cases b with
    | root=>exact .inl (.right sub)
    | left inner=>
      have larger:=gt_of_IsBST_right _ _ _ bst (sub.key_mem xa)
      have smaller:=lt_of_IsBST_left _ _ _ bst (inner.key_mem xb)
      omega
    | right inner=>exact ih (IsBST_right_of_IsBST bst) inner xb

private theorem root_firm_unique {h : Height} {y z : Nat} {l r : BinaryTree Nat}
    (hit : y∈(.node z l r : BinaryTree Nat)) (left : Cold h (h z) l)
    (right : Cold h (h z) r) (equal : h y=h z) : y=z := by
  rcases mem_node_iff.1 hit with equal|low|high
  · exact equal
  · have:=left y low;omega
  · have:=right y high;omega

theorem old_firm_date_unique {h : Height} {T : BinaryTree Nat} {x y z : Nat} (bst : T.IsBST)
    (has : x∈T) (fy : Firm h T y) (fz : Firm h T z) (sy : y∈visited T x)
    (sz : z∈visited T x) (equal : h y=h z) : y=z := by
  obtain ⟨l,r,atY,yl,yr⟩:=fy
  obtain ⟨a,b,atZ,zl,zr⟩:=fz
  rcases containing bst atY atZ ((hit_root_iff bst has atY).1 sy) ((hit_root_iff bst has atZ).1 sz) with sub|sub
  · exact root_firm_unique (sub.key_mem .here) zl zr equal
  · exact (root_firm_unique (sub.key_mem .here) yl yr equal.symm).symm

/-- Additional post-firm vertices can be credited once each whenever
they are touched, are mutually distinct, and are not same-pair losers. -/
theorem arrivals_budget {h : Height} {T : BinaryTree Nat} {x : Nat} {v : Int}
    (bst : T.IsBST) (has : x∈T) (fresh : Cold h v T) (ok : Valid h T)
    (extra : Finset Nat) (witness : ∀y∈extra,y∈visited T x ∧
      Firm (paint h v T x) (splay T x) y ∧ y∉losses (descend T x).2) :
    (losses (descend T x).2).length+extra.card+(firmKeys h T).card ≤
      ((visited T x).map h).toFinset.card+(firmKeys (paint h v T x) (splay T x)).card := by
  let A:=firmKeys h T
  let B:=firmKeys (paint h v T x) (splay T x)
  let L:=(losses (descend T x).2).toFinset
  let seen:=(visited T x).toFinset
  have old:(A∩seen).card≤((visited T x).map h).toFinset.card:=by
    apply card_le_card_of_injOn h
    · intro y ym
      exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_toFinset.1 (mem_inter.1 ym).2))
    · intro y ym z zm eq
      obtain ⟨yf,ys⟩:=mem_inter.1 ym
      obtain ⟨zf,zs⟩:=mem_inter.1 zm
      exact old_firm_date_unique bst has (mem_firmKeys.1 yf) (mem_firmKeys.1 zf)
        (List.mem_toFinset.1 ys) (List.mem_toFinset.1 zs) eq
  have paid (y : Nat) (ym : y∈L) : y∈seen ∧ y∈B := by
    have lost:=List.mem_toFinset.1 ym
    exact ⟨List.mem_toFinset.2 (loss_seen bst has lost),mem_firmKeys.2 (native_loser_firm bst has fresh ok lost)⟩
  have covered : (A \ seen)∪(L∪extra)⊆B:=by
    intro y ym
    rcases mem_union.1 ym with old|new
    · obtain ⟨fy,abs⟩:=mem_sdiff.1 old
      exact mem_firmKeys.2 (firm_survives bst has (mem_firmKeys.1 fy) (fun h=>abs (List.mem_toFinset.2 h)))
    · rcases mem_union.1 new with l|e
      · exact (paid _ l).2
      · exact mem_firmKeys.2 (witness _ e).2.1
  have d1:Disjoint (A \ seen) (L∪extra):=Finset.disjoint_left.2 (by
    intro y stay new
    apply (mem_sdiff.1 stay).2
    exact (mem_union.1 new).elim (fun h=>(paid _ h).1) (fun h=>List.mem_toFinset.2 (witness _ h).1))
  have d2:Disjoint L extra:=Finset.disjoint_left.2 (by
    intro y l e
    exact (witness y e).2.2 (List.mem_toFinset.1 l))
  have room:=card_le_card covered
  rw [card_union_of_disjoint d1,card_union_of_disjoint d2] at room
  have parts:=card_sdiff_add_card_inter A seen
  have count:L.card=(losses (descend T x).2).length:=List.toFinset_card_of_nodup (losses_nodup bst has)
  change _+_+A.card≤_+B.card
  omega

end
end SplayTraversal.Physical.Date
#print axioms SplayTraversal.Physical.Date.arrivals_budget
