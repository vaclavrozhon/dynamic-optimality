import SplayLaminar.MixedPartialReceipt
import SplayLaminar.Preorder
import SplayTraversal.DateHistory
import SplayTraversal.DateFirmArrival

namespace SplayLaminar.Mixed.PartialExecution
open SplayLaminar.Preorder
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
variable {H:PartialExecution}

theorem lost_firm {i:Fin H.dates} {y:Nat} (lost:H.Lost i y) :
    let T:=(H.queryState i)
    Date.Firm (Date.paint (Date.initial T) 1 T (H.word i)) (splay T (H.word i)) y :=
  Date.native_loser_firm (seq_bst H.initialBST H.word i.castSucc) (seq_member (H.present i) H.word i.castSucc)
    (Date.initial_fresh _) (Date.initial_valid (seq_bst H.initialBST H.word i.castSucc)) lost

/-- Receivers and all dictionary ranks between them and the target sit
inside the actual post-donor subtree. Its interior contains no other
key touched by the donor, and it survives every time step before the receiver. -/
theorem Recontact.losing_interval {i j:Fin H.dates} {y:Nat} (next:H.Recontact i j y)
    (lost:H.Lost i y) : ∃l r:BinaryTree Nat,
      WholeSubtree (.node y l r) (splay (H.queryState i) (H.word i)) ∧
      (∀k:Fin H.dates,i<k→k<j→H.word k∉(.node y l r:BinaryTree Nat)) ∧
      (∀v∈H.initial,min (H.word j) y ≤ v→v ≤ max (H.word j) y→v∈(.node y l r:BinaryTree Nat)) ∧
      (∀v∈(.node y l r:BinaryTree Nat),v∈(H.truePath i)→v=y) := by
  obtain ⟨l,r,sub,cl,cr⟩:=lost_firm lost
  obtain ⟨skip,receiver⟩:=next.frozen sub
  let T:=(H.queryState i)
  let t:=Date.paint (Date.initial T) 1 T (H.word i)
  have val {v} (seen:v∈(H.truePath i)):t v=1:=by
    change (if v∈(H.truePath i) then (1:Int) else _)=1
    exact ite_eq_left seen
  refine ⟨l,r,sub,skip,?_,?_⟩
  · intro v member lo hi
    have m:v∈T:=seq_member member _ _
    exact Date.interval_subtree sub (IsBST_splay T _ (seq_bst H.initialBST H.word i.castSucc)) receiver .here
      (Date.next_member.2 m) lo hi
  · intro v inside seen
    rcases mem_node_iff.1 inside with eq|a|b
    · exact eq
    · have h:t v<t y:=cl v a
      rw [val seen,val next.first] at h;omega
    · have h:t v<t y:=cr v b
      rw [val seen,val next.first] at h;omega

theorem Recontact.one_loser_per_row_pair {i j:Fin H.dates} {y z:Nat}
    (a:H.Recontact i j y) (b:H.Recontact i j z) (ya:H.Lost i y) (zb:H.Lost i z) : y=z := by
  let T:=(H.queryState i)
  let post:=splay T (H.word i)
  let t:=Date.paint (Date.initial T) 1 T (H.word i)
  have fy:Date.Firm t post y:=lost_firm ya
  have fz:Date.Firm t post z:=lost_firm zb
  have present : H.word j∈post:=by
    apply Date.next_member.2
    change H.word j∈(H.queryState i)
    exact seq_member (H.present j) _ _
  have bst:=IsBST_splay T (H.word i) (seq_bst H.initialBST H.word i.castSucc)
  have hit {v} (c:H.Recontact i j v) (firm:Date.Firm t post v) : v∈visited post (H.word j) :=by
    obtain ⟨l,r,sub,_,_⟩:=firm
    exact (hit_root_iff bst present sub).2 ((c.frozen sub).2)
  refine Date.old_firm_date_unique bst present fy fz (hit a fy) (hit b fz) ?_
  change (if y∈(H.truePath i) then (1:Int) else _)=(if z∈(H.truePath i) then 1 else _)
  rw [ite_eq_left a.first,ite_eq_left b.first]

theorem initial_seen (H:PartialExecution) (i:Fin H.dates) {y:Nat} (seen:y∈H.truePath i) : y∈H.initial :=by
  apply mem_iff_mem_toKeyList.2
  rw [←seq_keys H.initial H.word i.castSucc]
  exact mem_iff_mem_toKeyList.1 (visited_mem seen)

/-- Every original key between a sleeping losing key and its actual next *request*
is inaccessible on every intermediate scan, including as a non-source frame. -/
theorem Recontact.sleeping_cone {i j t : Fin H.dates} {z y : Nat}
    (nx : H.Recontact i j z) (los : H.Lost i z) (it : i < t) (tj : t < j)
    (lo : min (H.word j) z ≤ y) (hi : y ≤ max (H.word j) z) :
    y ∉ (H.truePath t) := by
  intro seen
  obtain ⟨l,r,sub,prior,interval,_⟩ := nx.losing_interval los
  let B : BinaryTree Nat := .node z l r
  have initial (s : Fin H.dates) : H.word s ∈ H.initial :=
    H.present s
  have start : WholeSubtree B (splaySeq H.initial H.word i.succ) := by
    rw [splaySeq_succ]
    exact sub
  have current : WholeSubtree B (H.queryState t) := by
    exact seq_frozen H.word H.initialBST initial i.succ t.castSucc it start
      (fun s hs st => prior s hs (st.trans tj))
  exact no_hit_whole (seq_bst H.initialBST _ _) (seq_member (H.present t) _ _) current
    (prior t it tj) (interval y (H.initial_seen t seen) lo hi) seen

/-- No other cohit at the issuing row can lie between a losing target and
the source of its next contact. -/
theorem Recontact.donor_cone {i j : Fin H.dates} {z y : Nat}
    (nx : H.Recontact i j z) (los : H.Lost i z)
    (seen : y ∈ (H.truePath i))
    (lo : min (H.word j) z ≤ y) (hi : y ≤ max (H.word j) z) : y=z := by
  obtain ⟨_,_,_,_,interval,clean⟩ := nx.losing_interval los
  exact clean _ (interval _ (H.initial_seen i seen) lo hi) seen

/-- At most one loss from a single issuing row can be collected from
a given side beyond a fixed boundary rank. -/
theorem Recontact.same_outer_side {i j l : Fin H.dates} {z y h : Nat}
    (a : H.Recontact i j z) (b : H.Recontact i l y)
    (la : H.Lost i z) (lb : H.Lost i y)
    (side : (H.word j ≤ h ∧ H.word l ≤ h ∧ h ≤ z ∧ h ≤ y) ∨
            (z ≤ h ∧ y ≤ h ∧ h ≤ H.word j ∧ h ≤ H.word l)) : z=y := by
  rcases le_total z y with zy|yz <;> rcases side with near|far
  · exact b.donor_cone lb a.first (by omega) (by omega)
  · exact (a.donor_cone la b.first (by omega) (by omega)).symm
  · exact (a.donor_cone la b.first (by omega) (by omega)).symm
  · exact b.donor_cone lb a.first (by omega) (by omega)

/-- The order comparison used when two nested daughter labels are
simultaneously live at a snapshot. -/
theorem Recontact.inner_order {i j t : Fin H.dates} {x y h : Nat}
    (a : H.Recontact i j x) (la : H.Lost i x) (it : i<t) (tj : t<j)
    (touch : y ∈ (H.truePath t)) :
    (H.word j ≤ h → h ≤ y → x < y) ∧ (h ≤ H.word j → y ≤ h → y < x) := by
  constructor <;> intro c d <;> by_contra! bad
  · exact a.sleeping_cone la it tj (by omega) (by omega) touch
  · exact a.sleeping_cone la it tj (by omega) (by omega) touch
end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.Recontact.sleeping_cone
