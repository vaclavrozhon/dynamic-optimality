import SplayLaminar.GeometricBands
import SplayLaminar.HistoryCertified

/-! Summing the true original fine-cell tariff on the geometric size
partition. All pieces, including long unary ones, use the same precision;
the total visit term in the integer estimate has coefficient one. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Classical Execution
noncomputable section

def fine (H:Execution) (p:Piece) := H.contacts (keys p.top) (datesOf H p.top)

private theorem palette_size (D X:Finset Nat) : (X.image (color D)).card≤2*D.card+1 := by
  apply (Finset.card_le_card (t:=range (2*D.card+1)) ?_).trans_eq (card_range _)
  intro a am
  obtain ⟨x,_,rfl⟩:=mem_image.1 am
  exact mem_range.2 (color_live D x)

theorem ordinary_piece (H:Execution) {p:Piece} (correct:Correct H.input p) (e:Nat) (ep:1≤e) :
    e*fine H p≤colorScale e*(2050*(keys p.top).card+hist H p.top)+volume H p.top := by
  have raw:=native_local H correct.whole correct.kept (D:=keys p.top) (Finset.Subset.refl _) (forks_names p.top) e ep
  have count:H.contacts (forksOf p.top) (datesOf H p.top)≤(2*(forksOf p.top).card+1)*(keys p.top).card:=by
    calc
      H.contacts (forksOf p.top) (datesOf H p.top) ≤ ∑_i∈datesOf H p.top,(2*(forksOf p.top).card+1) :=
        sum_le_sum (fun i _=>palette_size _ _)
      _=(2*(forksOf p.top).card+1)*(datesOf H p.top).card:=by simp [Nat.mul_comm]
      _≤_:=Nat.mul_le_mul_left _ (dates_card H _)
  have bound:2*(forksOf p.top).card+1≤2047:=by have h:=correct.forks;dsimp [base] at h;omega
  have npos:0<(keys p.top).card:=by
    apply card_pos.2
    cases e:p.top with
    | nil => exact (correct.live e).elim
    | node k l r=>exact ⟨k,keys_mem.2 .here⟩
  have nc:=count.trans (Nat.mul_le_mul_right _ bound)
  apply raw.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  change (keys p.top).card+H.contacts (forksOf p.top) (datesOf H p.top)+hist H p.top+1≤_
  omega

private theorem sum_mapped {α:Type} (L:List α) (f g:α→Nat) (same:∀x∈L,f x=g x) :
    (L.map f).sum=(L.map g).sum := congrArg List.sum (List.map_congr_left same)

private theorem sizes (H:Execution) :
    ((all H.input).map (fun p=>(keys p.top).card)).sum=(keys H.input).card := by
  have cv:=sum_mapped (all H.input) _ (fun p=>mass (fun _=>1) p.top) (fun p pm=>by
    have c:=(parts_spec _ _ (all_cap _) pm).1
    exact size_mass (subtree_ordered c.whole H.inputBST) c.kept)
  rw [cv,all,parts_mass,size_mass H.inputBST (Top.self _)]

theorem date_partition (H:Execution) (f:Nat→Nat) :
    ((all H.input).map (fun p=>∑i∈datesOf H p.top,f i)).sum=∑i∈H.allRows,f i := by
  have cv:=sum_mapped (all H.input) _ (fun p=>mass (atKey H f) p.top) (fun p pm=>by
    have c:=(parts_spec _ _ (all_cap _) pm).1
    exact actual_mass H f (subtree_ordered c.whole H.inputBST) c.kept)
  have rows:datesOf H H.input=H.allRows:=H.rows_all
  change ((all H.input).map (fun p=>∑i∈H.rowsOf (keys p.top),f i)).sum=_
  rw [cv,all,parts_mass,←rows]
  exact (actual_mass H f H.inputBST (Top.self _)).symm

private theorem pack (L:List Piece) (N P V K:Piece→Nat) (e D:Nat)
    (price:∀p∈L,e*K p≤D*(2050*N p+P p)+V p) :
    e*(L.map K).sum≤D*(2050*(L.map N).sum+(L.map P).sum)+(L.map V).sum := by
  induction L with
  | nil => simp
  | cons p l ih =>
    have one:=price p (.head _)
    have tail:=ih (fun q qm=>price q (.tail _ qm))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    linarith only [one,tail]

theorem fine_sum (H:Execution) (e:Nat) (ep:1≤e) :
    e*((all H.input).map (fine H)).sum ≤ (2057*colorScale e)*H.dates+H.rowCost H.allRows := by
  have bills:=pack (all H.input) (fun p=>(keys p.top).card) (fun p=>hist H p.top)
    (fun p=>volume H p.top) (fine H) e (colorScale e)
      (fun p pm=>ordinary_piece H (parts_spec _ _ (all_cap _) pm).1 e ep)
  have fees : ((all H.input).map (fun p=>hist H p.top)).sum=H.historical H.allRows:=date_partition H _
  have volumes : ((all H.input).map (fun p=>volume H p.top)).sum=H.rowCost H.allRows:=date_partition H _
  rw [sizes,fees,volumes] at bills
  have n:(keys H.input).card≤H.dates:=H.all_names_size
  have h:=H.certified_history
  apply bills.trans (Nat.add_le_add_right _ _)
  calc
    _ ≤ colorScale e*(2057*H.dates):=Nat.mul_le_mul_left _ (by omega)
    _ = _ :=by ring

theorem column_count (T:Tree) (i:Nat) :
    ((all T).filter (fun p=>p.level=i)).length*threshold i≤T.num_nodes := by
  let L:=all T
  have each:∀p∈L,(if p.level=i then threshold i else 0)≤(if p.level=i then p.ambient.num_nodes else 0):=by
    intro p pm
    by_cases eq:p.level=i
    · simpa [eq] using (eq ▸ (parts_spec _ _ (all_cap _) pm).1.lower)
    · simp [eq]
  have add (xs:List Piece) (bound:∀p∈xs,(if p.level=i then threshold i else 0)≤(if p.level=i then p.ambient.num_nodes else 0)) :
      (xs.filter (fun p=>p.level=i)).length*threshold i≤(xs.map (fun p=>if p.level=i then p.ambient.num_nodes else 0)).sum:=by
    induction xs with
    | nil=>simp
    | cons p l ih=>
      have one:=bound p (.head _)
      have tail:=ih (fun q m=>bound q (.tail _ m))
      by_cases h:p.level=i <;> simp [h,Nat.succ_mul] at one ⊢ <;> omega
  exact (add L each).trans (level_population _ _ (all_cap _) _)

#print axioms fine_sum
#print axioms date_partition
#print axioms column_count
end
end SplayLaminar.Preorder.Retained.Geometric
