import SplayLaminar.PacketResidents

/-! A selected key may take part in arbitrarily many cross-color matches.
A same-color loss spends its current availability until an effective FAR
change occurs, or the physical name retires. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}

def SameLoss (f:Nat→Nat) (y:Nat) (r:SweepRow hi l l' t u) : Prop :=
  ∃m a,r.ownMatch=some m ∧ (a,y)∈nearPairs m ∧ f a=f y

theorem hold_internal (r:SweepRow hi l l' t u) (ord:t.Ordered) (floor:∀v∈t.inorder,l≤v)
    (f:Nat→Nat) (sep:r.SingleColor f) {y} (surv:y∈u.inorder)
    (old:current f y t=.internal) (noReset:y∉r.resetsAt f) : current f y u=.internal := by
  have atMatch:=r.at_tag ord floor f surv sep
  have nocross : ¬r.Cross f y := by
    intro cross
    have ready:=(r.cross_survives_free ord f cross).2
    rw [ready,old] at atMatch
    cases atMatch
  rcases r.timing ord floor f surv noReset nocross sep with buried|same
  · exact buried
  · rw [same,old];rfl

theorem same_buries (r:SweepRow hi l l' t u) (ord:t.Ordered) (floor:∀v∈t.inorder,l≤v)
    (f:Nat→Nat) (sep:r.SingleColor f) {y} (loss:r.SameLoss f y) :
    (y∈t.inorder ∧ current f y t≠.internal) ∧ current f y u=.internal := by
  obtain ⟨m,p,given,edge,same⟩:=loss
  cases r with
  | idle | far => contradiction
  | own x T m' bst has lx hx src shape tape=>
    have eq:m'=m:=Option.some.inj given
    subst m'
    let r:=SweepRow.own l x T m bst has lx hx src shape tape
    have good:=clip_order x hi T bst
    rw [←shape] at good
    have fin:=r.ordered ord
    have cap:=(pair_edges m _ _).1 edge
    have post:=captured_after m none cap
    have personal:=(holder_origin _ _ _ _ post).1
    have pre:=(r.inventory floor y).1 personal
    have warm:=r.at_tag ord floor f personal sep
    have inner:=holder_value fin post
    have ready:=holder_value good (captured_was_root m none cap)
    have free:current f y r.atMatch=.free:=by simp [r,atMatch,current,←ready,tag]
    have cold:current f y m.after=.internal:=by simp [current,←inner,tag,same]
    refine ⟨⟨pre.1,?_⟩,cold⟩
    intro bad
    rw [free,bad] at warm
    cases warm
end SweepRow
namespace Sweep
variable {n hi : Nat}
def ready (S:Finset Nat) (f:Nat→Nat) (t:Tree):Finset Nat:=S.filter (fun y=>y∈t.inorder ∧ current f y t≠.internal)

theorem selected_internal_losses (H:Sweep n hi) {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f)
    (S:Finset Nat) :
    (∑i,(S.filter (fun y=>(H.step i).SameLoss f y)).card) ≤ S.card+∑i,((H.step i).resetsAt f).card := by
  let Q:=fun i=>ready S f (H.state i)
  let L:=fun i=>S.filter (fun y=>(H.step i).SameLoss f y)
  have localBill (i:Fin n) : (L i).card+(Q i.succ).card≤(Q i.castSucc).card+((H.step i).resetsAt f).card:=by
    let r:=H.step i
    have loss (y) (ym:y∈L i):=(H.step i).same_buries (H.ordered _) (H.real_floor _) f (one.weak H mono _) (Finset.mem_filter.1 ym).2
    have disjoint:Disjoint (L i) (Q i.succ):=Finset.disjoint_left.2 (by
      intro y lm qm
      exact (Finset.mem_filter.1 qm).2.2 (loss y lm).2)
    have subset:L i∪Q i.succ⊆Q i.castSucc∪r.resetsAt f:=by
      intro y ym
      rcases mem_union.1 ym with lm|qm
      · exact mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 lm).1,(loss y lm).1⟩)
      · obtain ⟨sel,live,available⟩:=mem_filter.1 qm
        by_cases reset:y∈r.resetsAt f
        · exact mem_union_right _ reset
        · refine mem_union_left _ (mem_filter.2 ⟨sel,((r.inventory (H.real_floor _) y).1 live).1,fun buried=>?_⟩)
          exact available (r.hold_internal (H.ordered _) (H.real_floor _) f (one.weak H mono _) live buried reset)
    rw [←Finset.card_union_of_disjoint disjoint]
    exact (card_le_card subset).trans (card_union_le ..)
  have all:=Finset.sum_le_sum (s:=univ) (fun i _=>localBill i)
  simp only [sum_add_distrib] at all
  have tel:= (Fin.sum_univ_castSucc (fun i=>(Q i).card)).symm.trans (Fin.sum_univ_succ (fun i=>(Q i).card))
  have cap:(Q 0).card≤S.card:=Finset.card_le_card (Finset.filter_subset ..)
  change (∑i,(L i).card)≤_
  omega
end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.selected_internal_losses
