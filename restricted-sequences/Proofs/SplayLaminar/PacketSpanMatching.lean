import SplayLaminar.PacketNearMeter

/-! A rank interval with no actual unpaired frame contains enough losers
to contract. The two unpaid positions are its source and the unique
pair crossing its upper boundary. -/
namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private def region (lo hi : Nat) (x : Nat) := decide (lo ≤ x ∧ x ≤ hi)
private def exceed (hi : Nat) (m : NearMatch) : Nat :=
  if ∀x∈nearKeys m, x ≤ hi then 0 else 1

private def losingKeys : NearMatch → List Nat
  | .source .. => []
  | .single _ _ tail => losingKeys tail
  | .pair b _ _ _ tail => b :: losingKeys tail

private theorem loss_list (m : NearMatch) : List.Sublist (losingKeys m) (nearKeys m) := by
  induction m with
  | source => simp [losingKeys,nearKeys]
  | single a A m ih => exact ih.cons _
  | pair b B a A m ih => exact (ih.cons _).cons₂ _

private theorem loss_iff (m : NearMatch) (y : Nat) : y∈losingKeys m ↔ ∃a,(a,y)∈nearPairs m := by
  induction m with
  | source => simp [losingKeys,nearPairs]
  | single a A m ih => exact ih
  | pair b B a A m ih => simp [losingKeys,nearPairs,ih]; aesop

private theorem exceed_mono {m t : NearMatch} (hi : Nat) (sub : ∀x∈nearKeys t,x∈nearKeys m) :
    exceed hi t ≤ exceed hi m := by
  unfold exceed
  split_ifs with small big big; all_goals first | omega | exact False.elim (small (fun x hx=>big x (sub x hx)))

private theorem tally (m : NearMatch) (ord : m.before.Ordered) (lo hi : Nat)
    (paired : ∀x∈singleNames m,lo≤x → x≤hi → False) :
    ((nearKeys m).filter (region lo hi)).length ≤
      2*((losingKeys m).filter (region lo hi)).length + 1 + exceed hi m := by
  induction m with
  | source x X =>
    simp only [nearKeys,losingKeys,List.filter_cons,List.filter_nil]
    split <;> simp
  | single a A m ih =>
    have down := (node_bounds ord).1
    have smaller := ih down (fun x h=>paired x (mem_insert_of_mem h))
    have rise := exceed_mono (m:=.single a A m) (t:=m) hi (fun x h=>List.mem_cons_of_mem _ h)
    have outside : region lo hi a=false := by
      apply decide_eq_false
      intro both
      exact paired a (by simp [singleNames]) both.1 both.2
    simp only [nearKeys,losingKeys,List.filter_cons,outside,Bool.false_eq_true,ite_false]
    omega
  | pair b B a A m ih =>
    obtain ⟨inner,_,bGreater,_⟩ := node_bounds ord
    obtain ⟨down,_,aGreater,_⟩ := node_bounds inner
    have smaller := ih down paired
    have rise := exceed_mono (m:=.pair b B a A m) (t:=m) hi (fun x h=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have ab : a<b := bGreater a (by simp [inorder])
    by_cases bin : region lo hi b=true
    · simp only [nearKeys,losingKeys,List.filter_cons,bin,ite_true,List.length_cons]
      split <;> simp_all only [List.length_cons] <;> omega
    have boff : region lo hi b=false := Bool.eq_false_iff.mpr bin
    simp only [nearKeys,losingKeys,List.filter_cons,boff,Bool.false_eq_true,ite_false]
    by_cases ain : region lo hi a=true
    · obtain ⟨al,ah⟩ := of_decide_eq_true ain
      have bh : hi<b := by
        by_contra! fit
        exact bin (decide_eq_true ⟨al.trans ab.le,fit⟩)
      have no : exceed hi m=0 := by
        unfold exceed
        apply ite_eq_left
        intro x hx
        exact (aGreater x (near_inorder (m:=m) (List.mem_toFinset.2 hx))).le.trans ah
      have yes : exceed hi (.pair b B a A m)=1 := by
        unfold exceed
        apply ite_eq_right
        intro all_
        exact bh.not_ge (all_ b (List.mem_cons_self ..))
      simp only [ain,ite_true,List.length_cons]
      omega
    · simp only [Bool.eq_false_iff.mpr ain,Bool.false_eq_true,ite_false]
      omega

/-- Literal root and loser cardinalities for one complete original near
matching. Unmatched sites may occur anywhere outside the chosen hull. -/
theorem span_matching (m : NearMatch) (ord : m.before.Ordered) (lo hi : Nat)
    (paired : ∀x∈singleNames m,lo≤x → x≤hi → False) :
    ((ends m).filter (fun x=>lo≤x ∧ x≤hi)).card ≤
      2 * ((ends m).filter (fun y=>lo≤y ∧ y≤hi ∧ ∃x,(x,y)∈nearPairs m)).card + 2 := by
  have book := tally m ord lo hi paired
  have nodup : (nearKeys m).Nodup := near_spine m ▸ ((spine_order m.before ord).1.imp Nat.ne_of_gt)
  have dnd := (loss_list m).nodup nodup
  have first : ((ends m).filter (fun x=>lo≤x ∧ x≤hi))=((nearKeys m).filter (region lo hi)).toFinset := by
    ext y
    simp [ends,region]
  have second : ((ends m).filter (fun y=>lo≤y ∧ y≤hi ∧ ∃x,(x,y)∈nearPairs m))
      = ((losingKeys m).filter (region lo hi)).toFinset := by
    ext y
    simp only [ends,mem_filter,List.mem_toFinset,List.mem_filter,region,decide_eq_true_eq]
    rw [←loss_iff]
    have included := (loss_list m).subset (a:=y)
    tauto
  rw [first,second,List.toFinset_card_of_nodup (nodup.filter _),List.toFinset_card_of_nodup (dnd.filter _)]
  unfold exceed at book
  split at book <;> omega

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.span_matching
