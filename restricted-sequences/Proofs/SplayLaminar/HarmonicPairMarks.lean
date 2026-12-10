import SplayLaminar.CappedPairCost

/-! In a far matching it suffices to count the colors of the actual
losers and singleton frames. A color consisting solely of wins is
sponsored by a distinct color containing its immediately preceding loser. -/
namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe DequeSplay DequeSplay.RightCompiler Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def paidColors (f : Nat→Nat) (m : Matching) : Finset Nat :=
  colors f (lost m++singleKeys m)

private theorem paid_lost (f : Nat→Nat) (m : Matching) {z} (hit:z∈lost m) : f z∈paidColors f m :=
  mem_image.2 ⟨z,List.mem_toFinset.2 (List.mem_append_left _ hit),rfl⟩
private theorem paid_single (f : Nat→Nat) (m : Matching) {z} (hit:z∈singleKeys m) : f z∈paidColors f m :=
  mem_image.2 ⟨z,List.mem_toFinset.2 (List.mem_append_right _ hit),rfl⟩

theorem contacts_le_two_paid (f : Nat→Nat) (m : Matching)
    (ordered : (contacts m).Pairwise (fun a b=> f a≤f b)) :
    (colors f (contacts m)).card≤2*(paidColors f m).card := by
  let C:=paidColors f m
  let thin:=fun c=>decide (c∉C)
  have lost0 : ((lost m).filter (thin ∘ f))=[] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro x xm
    obtain ⟨seen,out⟩:=List.mem_filter.1 xm
    exact (of_decide_eq_true out) (paid_lost f m seen)
  have single0 : ((singleKeys m).filter (thin ∘ f))=[] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro x xm
    obtain ⟨seen,out⟩:=List.mem_filter.1 xm
    exact (of_decide_eq_true out) (paid_single f m seen)
  have bd: (boundary f thin m).toFinset ⊆ C := by
    intro c mem
    obtain ⟨x,xin,eq,off⟩:=boundary_mem f thin m (List.mem_toFinset.1 mem)
    by_contra missing
    simp [thin,missing] at off
  have bound := card_le_card bd
  rw [List.toFinset_card_of_nodup (boundary_nodup f thin m ordered)] at bound
  have charge := contact_tally f thin m
  rw [lost0,single0] at charge
  let other:=(contacts m).filter (thin ∘ f)
  have cover : colors f (contacts m) ⊆ C ∪ colors f other := by
    intro c mem
    obtain ⟨x,seen,rfl⟩:=mem_image.1 mem
    by_cases paid_:f x∈C
    · exact mem_union_left _ paid_
    · exact mem_union_right _ (mem_image.2 ⟨x,List.mem_toFinset.2 (List.mem_filter.2
        ⟨List.mem_toFinset.1 seen,decide_eq_true paid_⟩),rfl⟩)
  have total := (card_le_card cover).trans (card_union_le ..)
  have rest:(colors f other).card≤other.length:=
    (card_image_le).trans (List.toFinset_card_le ..)
  simp only [List.length_nil,Nat.mul_zero,Nat.zero_add] at charge
  change other.length≤(boundary f thin m).length at charge
  change (colors f (contacts m)).card≤2*C.card
  omega

private theorem boundary_enters {f : Nat→Nat} {c : Nat} (m:Matching)
    (ord : (contacts m).Pairwise (fun a b=>f a≤f b)) (bigger : ∀z∈contacts m,c≤f z) :
    boundary f (fun v=>decide (v=c)) m=[] := by
  induction m with
  | done => rfl
  | single a A tail ih=> exact ih ord.tail (fun z zm=>bigger z (List.mem_cons_of_mem _ zm))
  | pair a A b B tail ih=>
    have right := ih ord.tail.tail (fun z zm=>bigger z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ zm)))
    have aa:=bigger a (List.mem_cons_self ..)
    have ab:=List.rel_of_pairwise_cons ord (List.mem_cons_self (a:=b))
    by_cases eq:f b=c
    · have ae:f a=c:=by omega
      simp [boundary,eq,ae,right]
    · simp [boundary,eq,right]

private theorem one_incoming (f : Nat→Nat) (c:Nat) (m:Matching)
    (ord : (contacts m).Pairwise (fun a b=>f a≤f b)) :
    (boundary f (fun v=>decide (v=c)) m).length≤1 := by
  induction m with
  | done => simp [boundary]
  | single a A m ih=> exact ih ord.tail
  | pair a A b B m ih=>
    have old:=ih ord.tail.tail
    by_cases yes:f b=c
    · have empty:=boundary_enters (f:=f) (c:=c) m ord.tail.tail (fun z zm=>yes ▸ List.rel_of_pairwise_cons ord.tail zm)
      simp [boundary,yes,empty]
      split <;> simp
    · simpa [boundary,yes] using old

def freq (f : Nat→Nat) (c:Nat) (xs:List Nat) : Nat :=
  (xs.filter (fun y=>decide (f y=c))).length

theorem paid_frequency (f:Nat→Nat) (m:Matching) (ordered:(contacts m).Pairwise (fun a b=>f a≤f b))
    {c:Nat} (paid:c∈paidColors f m) :
    freq f c (contacts m)≤3*(freq f c (lost m)+freq f c (singleKeys m)) := by
  obtain ⟨y,ym,eq⟩:=mem_image.1 paid
  have nonempty : 1≤freq f c (lost m)+freq f c (singleKeys m) := by
    have hit:y∈((lost m++singleKeys m).filter (fun z=>decide (f z=c))) :=
      List.mem_filter.2 ⟨List.mem_toFinset.1 ym,decide_eq_true eq⟩
    have pos:=List.length_pos_of_mem hit
    simp only [List.filter_append,List.length_append] at pos
    unfold freq
    omega
  have tally:=contact_tally f (fun v=>decide (v=c)) m
  change freq f c (contacts m) ≤ 2*freq f c (lost m)+freq f c (singleKeys m)+_ at tally
  have bound:=one_incoming f c m ordered
  omega

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.contacts_le_two_paid
#print axioms SplayLaminar.Arm.Capped.paid_frequency
