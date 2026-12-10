import SplayTraversal.DateFirm

/-! Counting the leaves certified by actual same-direction double rotations.
The full dictionary's initial negative-depth priority makes every initial
key eligible, canceling the terminal count even for partial query words. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def firmKeys (h : Height) (T : BinaryTree Nat) := T.toKeyList.toFinset.filter (Firm h T)

theorem firm_present {h T y} (firm : Firm h T y) : y∈T := by
  obtain ⟨l,r,whole,_,_⟩:=firm
  exact whole.key_mem (.here : y∈(.node y l r : BinaryTree Nat))

@[simp] theorem mem_firmKeys {h T y} : y∈firmKeys h T ↔ Firm h T y := by
  constructor
  · intro p;exact (mem_filter.1 p).2
  · intro p;exact mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (firm_present p)),p⟩

theorem firms_le_size (h : Height) (T : BinaryTree Nat) :
    (firmKeys h T).card ≤ T.toKeyList.toFinset.card := card_le_card (filter_subset ..)

theorem firms_initial_size (T : BinaryTree Nat) (full : ∀y∈T,Firm (initial T) T y) :
    (firmKeys (initial T) T).card=T.toKeyList.toFinset.card := by
  congr 1;ext y
  exact mem_firmKeys.trans ⟨fun f=>List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (firm_present f)),
    fun hit=>full y (mem_iff_mem_toKeyList.2 (List.mem_toFinset.1 hit))⟩

theorem firm_row {h : Height} {T : BinaryTree Nat} {x : Nat} {v : Int} (bst : T.IsBST)
    (has : x∈T) (fresh : Cold h v T) (valid : Valid h T) :
    (losses (descend T x).2).length+(firmKeys h T).card ≤
     (marks h T x).card+(firmKeys (paint h v T x) (splay T x)).card := by
  let A:=firmKeys h T
  let B:=firmKeys (paint h v T x) (splay T x)
  let L:=(losses (descend T x).2).toFinset
  let seen:=(visited T x).toFinset
  have marked : A∩seen ⊆ marks h T x:=by
    intro y m
    obtain ⟨f,atRow⟩:=mem_inter.1 m
    have old:=mem_firmKeys.1 f
    exact mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (firm_present old)),
      firm_strict bst has old (List.mem_toFinset.1 atRow)⟩
  have paid (y : Nat) (ym : y∈L) : y∈seen ∧ y∈B:=by
    have lost:=List.mem_toFinset.1 ym
    exact ⟨List.mem_toFinset.2 (loss_seen bst has lost),
      mem_firmKeys.2 (native_loser_firm bst has fresh valid lost)⟩
  have covered : (A \ seen)∪L ⊆ B:=by
    intro y ym
    rcases mem_union.1 ym with stay|new
    · obtain ⟨f,out⟩:=mem_sdiff.1 stay
      exact mem_firmKeys.2 (firm_survives bst has (mem_firmKeys.1 f) (fun hit=>out (List.mem_toFinset.2 hit)))
    · exact (paid _ new).2
  have disjoint:Disjoint (A \ seen) L:=Finset.disjoint_left.2 (by
    intro y stay new;exact (mem_sdiff.1 stay).2 (paid _ new).1)
  have fits:=card_le_card covered
  rw [card_union_of_disjoint disjoint] at fits
  have marksCap:=card_le_card marked
  have parts:=card_sdiff_add_card_inter A seen
  have count:L.card=(losses (descend T x).2).length:=List.toFinset_card_of_nodup (losses_nodup bst has)
  change _+A.card≤_+B.card
  omega

/-- A full physical native history pays all same-direction pairs against
the strict marks, because its terminal firm vertices are a subset of the same
dictionary that was entirely firm at its first date. -/
theorem total_firms {n : Nat} (ts : Fin (n+1)→BinaryTree Nat) (heights : Fin (n+1)→Height)
    (w : Fin n→Nat) (clock : Fin n→Int) (sameKeys : (ts (Fin.last n)).toKeyList=(ts 0).toKeyList)
    (allFirm : ∀y∈ts 0,Firm (heights 0) (ts 0) y)
    (bst : ∀i : Fin n,(ts i.castSucc).IsBST) (has : ∀i,w i∈ts i.castSucc)
    (fresh : ∀i,Cold (heights i.castSucc) (clock i) (ts i.castSucc))
    (valid : ∀i : Fin n,Valid (heights i.castSucc) (ts i.castSucc))
    (treeStep : ∀i,ts i.succ=splay (ts i.castSucc) (w i))
    (heightStep : ∀i,heights i.succ=paint (heights i.castSucc) (clock i) (ts i.castSucc) (w i)) :
    (∑i : Fin n,(losses (descend (ts i.castSucc) (w i)).2).length) ≤
      ∑i : Fin n,(marks (heights i.castSucc) (ts i.castSucc) (w i)).card := by
  let stock:=fun t=> (firmKeys (heights t) (ts t)).card
  have row (i : Fin n) := firm_row (bst i) (has i) (fresh i) (valid i)
  have step (i : Fin n) : (losses (descend (ts i.castSucc) (w i)).2).length+stock i.castSucc≤
      (marks (heights i.castSucc) (ts i.castSucc) (w i)).card+stock i.succ:=by
    simpa only [stock,treeStep,heightStep] using row i
  have sum:=Finset.sum_le_sum (s:=univ) (fun i _=>step i)
  rw [sum_add_distrib,sum_add_distrib] at sum
  have ledger:=(Fin.sum_univ_castSucc stock).symm.trans (Fin.sum_univ_succ stock)
  have room:=firms_le_size (heights (Fin.last n)) (ts (Fin.last n))
  rw [sameKeys] at room
  have initial : (ts 0).toKeyList.toFinset ⊆ firmKeys (heights 0) (ts 0) :=by
    intro y hit
    exact mem_firmKeys.2 (allFirm y (mem_iff_mem_toKeyList.2 (List.mem_toFinset.1 hit)))
  have endLe:stock (Fin.last n) ≤ stock 0:=room.trans (card_le_card initial)
  omega

end
end SplayTraversal.Physical.Date
#print axioms SplayTraversal.Physical.Date.firm_row
#print axioms SplayTraversal.Physical.Date.total_firms
