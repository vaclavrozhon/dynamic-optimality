import SplayLaminar.SparseAtomFlow
import SplayLaminar.OwnMaximum

/-! Each unmatched true near-frame is outside the original search cell
or belongs to a physical rank retiring at this very owner. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
open DequeSplay DequeSplay.Relaxed DequeSplay.StaticPath
noncomputable section
variable (E : PartialExecution)

def state (i : Fin E.dates) := splaySeq E.initial E.word i.castSucc
def pathKeys (i : Fin E.dates) := (descend (E.state i) (E.word i)).2.map Frame.key
def ownBill (i : Fin E.dates) := (outsideKeys E.initial E.word i).length+(E.support.filter (E.Own i)).card+2

theorem path_info (i : Fin E.dates) : (E.pathKeys i).Nodup ∧
    (∀x∈E.pathKeys i,x∈E.skeleton.sparseHits E.initial i) := by
  have native:=visited_native (seq_bst E.initialBST E.word i.castSucc) (seq_member (E.present i) E.word i.castSucc)
  have nodup:=visited_nodup (E.word i) (seq_bst E.initialBST E.word i.castSucc)
  rw [native,List.nodup_append] at nodup
  refine ⟨List.nodup_reverse.1 nodup.1,?_⟩
  intro x xm
  change x∈visited (splaySeq E.initial E.word i.castSucc) (E.word i)
  rw [native]
  exact List.mem_append_left _ (List.mem_reverse.2 xm)

theorem misses_paid {i : Fin E.dates} (f : Nat→Bool)
    (owns : ∀y, f y=true→InComponent E.word i y → E.Own i y) :
    ((E.pathKeys i).filter f).length + 2 ≤ E.ownBill i := by
  let bag:=((E.pathKeys i).filter f).toFinset
  have sub : bag⊆(outsideKeys E.initial E.word i).toFinset ∪ E.support.filter (E.Own i) := by
    intro y ym
    obtain ⟨on,val⟩:=List.mem_filter.1 (List.mem_toFinset.1 ym)
    by_cases inside : InComponent E.word i y
    · exact mem_union_right _ (mem_filter.2 ⟨E.seen_in_support i ((E.path_info i).2 _ on),owns y val inside⟩)
    · exact mem_union_left _ (List.mem_toFinset.2 (List.mem_filter.2 ⟨on,decide_eq_true inside⟩))
  have count:=(card_le_card sub).trans (card_union_le ..)
  change ((E.pathKeys i).filter f).toFinset.card≤_ at count
  rw [List.toFinset_card_of_nodup ((E.path_info i).1.filter f)] at count
  exact Nat.add_le_add_right (count.trans (Nat.add_le_add_right (List.toFinset_card_le _) _)) _

theorem near_min {i : Fin E.dates} {cap : Nat} (inside : E.word i≤cap)
    (empty : ∀z,z∉(E.skeleton.row i.val).left) :
    ∃m : NearMatch,m.before=clip (E.word i) cap (E.state i) ∧
      m.after=clip (E.word i+1) cap (splay (E.state i) (E.word i)) ∧ m.sourceName=E.word i ∧ m.singles≤E.ownBill i := by
  let x:=E.word i
  let T:=E.state i
  have bst : T.IsBST:=seq_bst E.initialBST _ _
  have has : x∈T:=seq_member (E.present i) _ _
  let N:=T.toKeyList.sum+cap
  have capN:cap≤N:=Nat.le_add_left _ _
  have bound (f : Frame Nat) (fm:f∈(descend T x).2):f.key≤N:=by
    have m: f.key∈T.toKeyList:=mem_iff_mem_toKeyList.1 ((search_facts x T bst).keys f fm)
    exact (List.single_le_sum (fun a _=>Nat.zero_le a) _ m).trans (Nat.le_add_right _ _)
  obtain ⟨m,pre,post,src,n,_⟩:=actual_near T bst has (inside.trans capN)
  have ord:m.before.Ordered:=pre ▸ clip_order _ _ _ bst
  have sh:=m.near_shapes cap (src ▸ inside) ord
  have single:=m.near_singles cap
  have mix:=m.mixed_le_one cap ord
  rw [miss_filter _ _ _ bound] at n
  have pay:=E.misses_paid (i:=i) (fun y=>decide (y≤x)) (by
    intro y le cell
    have yx : y≤x:=of_decide_eq_true le
    apply E.empty_daughter_owns cell
    intro z zm edge
    rcases edge with a|b
    · exact empty _ (((E.skeleton.source_side i.isLt zm).1).1 a.2)
    · exact yx.not_gt b.1)
  change ((descend T x).2.map Frame.key |>.filter (fun y=>decide (y≤x))).length+2≤_ at pay
  exact ⟨m.nearCut cap,sh.1.trans (pre ▸ below_clip capN x T),sh.2.trans (post ▸ below_clip capN (x+1) _),
    (m.near_source _).trans src,by omega⟩

theorem near_max {i : Fin E.dates} {N l : Nat} (inside : l≤E.word i) (bound : ∀y∈E.state i,y≤N)
    (empty : ∀z,z∉(E.skeleton.row i.val).right) :
    ∃m : NearMatch,m.before=clip (N-E.word i) (N-l) (invT N (E.state i)) ∧
      m.after=clip (N-E.word i+1) (N-l) (invT N (splay (E.state i) (E.word i))) ∧ m.sourceName=N-E.word i ∧
      m.singles≤E.ownBill i := by
  let x:=E.word i
  let T:=E.state i
  have bst:T.IsBST:=seq_bst E.initialBST _ _
  have has:x∈T:=seq_member (E.present i) _ _
  have xN:=bound x has
  have bst':=inv_bst bst bound
  have has':N-x∈invT N T:=by
    rw [mem_iff_mem_toKeyList,inv_keys]
    exact List.mem_map.2 ⟨x,List.mem_reverse.2 (mem_iff_mem_toKeyList.1 has),rfl⟩
  obtain ⟨m,pre,post,src,n,_⟩:=actual_near (invT N T) bst' has' (Nat.sub_le N x)
  have ord:m.before.Ordered:=pre ▸ clip_order _ _ _ bst'
  have xle:N-x≤N-l:=Nat.sub_le_sub_left inside _
  have sh:=m.near_shapes (N-l) (src ▸ xle) ord
  have ante : (m.nearCut (N-l)).before=clip (N-x) (N-l) (invT N T):=sh.1.trans (pre ▸ below_clip (Nat.sub_le ..) _ _)
  have out : (m.nearCut (N-l)).after=clip (N-x+1) (N-l) (invT N (splay T x)):=by
    rw [←inv_splay xN bound]
    exact sh.2.trans (post ▸ below_clip (Nat.sub_le ..) _ _)
  have fb (f : Frame Nat) (fm:f∈(descend T x).2) : f.key≤N:=bound _ ((search_facts x T bst).keys f fm)
  rw [inv_descend xN bound,reflected_misses _ xN fb] at n
  have pay:=E.misses_paid (i:=i) (fun y=>decide (x≤y)) (by
    intro y ge cell
    have xy:x≤y:=of_decide_eq_true ge
    apply E.empty_daughter_owns cell
    intro z zm edge
    rcases edge with a|b
    · exact xy.not_gt a.1
    · exact empty _ (((E.skeleton.source_side i.isLt zm).2).1 b.2))
  change ((descend T x).2.map Frame.key |>.filter (fun y=>decide (x≤y))).length+2≤_ at pay
  have single:=m.near_singles (N-l)
  have mix:=m.mixed_le_one (N-l) ord
  exact ⟨_,ante,out,(m.near_source _).trans src,by omega⟩

theorem own_bill_total : (∑i : Fin E.dates,E.ownBill i)≤4*E.support.card+6*E.dates := by
  simp only [ownBill,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  have a:=E.outside_budget
  have b:=E.own_end_budget
  omega

#print axioms near_min
#print axioms near_max
#print axioms own_bill_total
end
end SplayLaminar.Preorder.PartialExecution
