import SplayLaminar.SparseGaps
import SplayLaminar.SparsePhysicalCost
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical Finset Classical
noncomputable section
variable (E : PartialExecution)

def names (i : Fin E.dates) := (E.skeleton.componentHits E.initial i).toFinset

def contacts (D : Finset Nat) := ∑i : Fin E.dates,((E.names i).image (color D)).card

theorem contacts_le (D : Finset Nat) (real : ∀d∈D,d∈E.input) :
    E.contacts D ≤ (E.scene D).account.cost+2*E.dates := by
  let S:=E.scene D
  let rows:=fun i : Fin E.dates=>(E.names i).image (color D)
  have row (i : Fin E.dates) : (rows i).card≤(S.fine.filter (fun z=>z.1=i.val)).card+2 := by
    let F:=hull D (E.skeleton.row i.val)
    have outside:=E.outside_two i (E.names i) D
      (fun _ m=>(E.skeleton.componentHits_mem.1 (List.mem_toFinset.1 m)).2) real
    have inside : ((rows i).filter F.Has).card≤(S.fine.filter (fun z=>z.1=i.val)).card := by
      apply card_le_card_of_injOn (fun j : Nat=>(i.val,j))
      · intro j jm
        obtain ⟨fromRow,fits⟩:=mem_filter.1 jm
        obtain ⟨x,xm,rfl⟩:=mem_image.1 fromRow
        have seen:=E.skeleton.componentHits_mem.1 (List.mem_toFinset.1 xm)
        have pos : (forks D (E.skeleton.row i.val)).Nonempty := by
          by_contra no
          have empty : F.hi=0:=by simp [F,hull,no]
          have upper:=fits.2
          omega
        have occupied : (i.val,x)∈S.occupied:=mem_filter.2
          ⟨E.site_row.2 seen,F,E.skeleton.mem_active.2 ⟨⟨i.isLt,pos⟩,rfl⟩,fits⟩
        exact mem_filter.2 ⟨mem_image.2 ⟨_,occupied,rfl⟩,rfl⟩
      · exact fun _ _ _ _ eq=>congrArg Prod.snd eq
    have halves:=card_filter_add_card_filter_not (s:=rows i) (p:=F.Has)
    change ((rows i).filter (fun c=>¬F.Has c)).card ≤ 2 at outside
    omega
  have total:=sum_le_sum (s:=univ) (fun i _=>row i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  let g:=fun i : Nat=>(S.fine.filter (fun z=>z.1=i)).card
  have fibre : (∑i : Fin E.dates,g i.val)≤S.fine.card := by
    rw [Fin.sum_univ_eq_sum_range g E.dates]
    unfold g
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  exact total.trans (Nat.add_le_add fibre (Nat.mul_comm _ _).le)

#print axioms contacts_le
end
end SplayLaminar.Preorder.PartialExecution
