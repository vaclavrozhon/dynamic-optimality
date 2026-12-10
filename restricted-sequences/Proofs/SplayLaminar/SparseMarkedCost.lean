import SplayLaminar.SparseInventory
import SplayLaminar.SparseEmptyGaps

/-! Marking every requested rank leaves only source-free gaps. The
physical volume then expands from the laminar account at absolute cost. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayOrdinary SplayTree BinaryTree Finset Classical
noncomputable section
variable (E : PartialExecution)

theorem gap_dates (D : Finset Nat) :
    (∑c∈range (2*D.card+1),((E.byColor D c).image Prod.fst).card)≤E.contacts D := by
  let S:=(E.scene D).sites
  let C:=fun i : Fin E.dates=>(E.names i).image (color D)
  let table:=univ.biUnion (fun i : Fin E.dates=>(C i).image (fun c=>(c,i.val)))
  have land (z : Nat×Nat) (_ : z∈S) : color D z.2∈range (2*D.card+1):=mem_range.2 (color_live D _)
  have sub : S.image (fun z=>(color D z.2,z.1))⊆table := by
    intro v vm
    obtain ⟨z,zm,rfl⟩:=mem_image.1 vm
    obtain ⟨h,hit,live⟩:=E.sites_mem.1 zm
    let i : Fin E.dates:=⟨z.1,h⟩
    have m : z.2∈E.names i:=List.mem_toFinset.2 (E.skeleton.componentHits_mem.2 ⟨hit,live⟩)
    exact mem_biUnion.2 ⟨i,mem_univ _,mem_image.2 ⟨_,mem_image_of_mem _ m,rfl⟩⟩
  exact (sum_image_fibers S _ (fun z=>color D z.2) Prod.fst land).le.trans
    ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _=>card_image_le))))

theorem gap_sizes (D : Finset Nat) :
    (∑c∈range (2*D.card+1),((E.byColor D c).image Prod.snd).card)≤E.support.card := by
  have sub (c : Nat) : (E.byColor D c).image Prod.snd⊆E.support.filter (fun y=>color D y=c) := by
    intro y ym
    obtain ⟨z,zm,rfl⟩:=mem_image.1 ym
    have info:=mem_filter.1 zm
    obtain ⟨h,seen,_⟩:=E.sites_mem.1 info.1
    exact mem_filter.2 ⟨E.seen_in_support ⟨z.1,h⟩ seen,info.2⟩
  have r:=sum_le_sum (s:=range (2*D.card+1)) (fun c _=>card_le_card (sub c))
  rw [sum_card_fiberwise_eq_card_filter] at r
  exact r.trans (card_filter_le ..)

theorem active_card (D : Finset Nat) :
    (∑i : Fin E.dates,(E.names i).card)=(E.scene D).sites.card := by
  change _=(E.skeleton.sparseSites E.initial).card
  unfold Execution.sparseSites
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact (card_image_of_injective _ (fun y z (eq : (i.val,y)=(i.val,z))=>congrArg Prod.snd eq)).symm
  · intro i _ j _ ne
    apply disjoint_left.2
    intro z zi zj
    obtain ⟨x,_,eq⟩:=mem_image.1 zi
    obtain ⟨y,_,eq'⟩:=mem_image.1 zj
    exact ne (Fin.ext (congrArg Prod.fst (eq.trans eq'.symm)))

theorem marked_expansion (D : Finset Nat) (marked : ∀i : Fin E.dates,E.word i∈D)
    (real : ∀d∈D,d∈E.input) :
    E.visits≤2^4*(E.support.card+E.dates+12*E.dates+(E.scene D).account.cost) := by
  let S:=(E.scene D).sites
  let U:=range (2*D.card+1)
  have land (z : Nat×Nat) (_ : z∈S) : color D z.2∈U:=mem_range.2 (color_live D _)
  have count : (∑c∈U,(E.byColor D c).card)=S.card := by
    change (∑c∈U,(S.filter (fun z=>color D z.2=c)).card)=_
    rw [sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (filter_eq_self.2 land)
  have fees : (∑c∈U,∑z∈E.byColor D c,E.fee z)=∑z∈S,E.fee z :=
    sum_fiberwise_of_maps_to land E.fee
  have grouped:=sum_le_sum (s:=U) (fun c hc=>E.color_visits D marked c (mem_range.1 hc))
  simp only [sum_add_distrib,←mul_sum,count,fees] at grouped
  have dates:=E.gap_dates D
  have sizes:=E.gap_sizes D
  have partners:=E.set_partners D S (Subset.rfl)
  have contacts:=E.contacts_le D real
  have outer:=E.partition
  rw [E.active_card D] at outer
  change E.visits≤S.card+(3*E.support.card+4*E.dates) at outer
  change (∑i∈U,((E.byColor D i).image Prod.fst).card)≤E.contacts D at dates
  change (∑i∈U,((E.byColor D i).image Prod.snd).card)≤E.support.card at sizes
  change _≤16*(_+_+_+_)
  omega

#print axioms marked_expansion
end
end SplayLaminar.Preorder.PartialExecution
