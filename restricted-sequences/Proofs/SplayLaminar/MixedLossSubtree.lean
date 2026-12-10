import SplayLaminar.MixedLossRecontact
import SplayTraversal.DateHistory
import SplayTraversal.DateFirmArrival

namespace SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
variable {H:SplayLaminar.Mixed.Execution}

theorem lost_firm {i:Fin H.dates} {y:Nat} (lost:H.Lost i y) :
    let T:=(H.atDate i.val).state
    Date.Firm (Date.paint (Date.initial T) 1 T (H.word i)) (splay T (H.word i)) y :=
  Date.native_loser_firm (H.native_bst i.isLt) (H.native_has i.isLt)
    (Date.initial_fresh _) (Date.initial_valid (H.native_bst i.isLt)) lost

/-- Receivers and all dictionary ranks between them and the target sit
inside the actual post-donor subtree. Its interior contains no other
key touched by the donor, and it survives every time step before the receiver. -/
theorem Recontact.losing_interval {i j:Fin H.dates} {y:Nat} (next:H.Recontact i j y)
    (lost:H.Lost i y) : ∃l r:BinaryTree Nat,
      WholeSubtree (.node y l r) (splay (H.atDate i.val).state (H.word i)) ∧
      (∀k:Fin H.dates,i<k→k<j→H.word k∉(.node y l r:BinaryTree Nat)) ∧
      (∀v∈H.initial,min (H.word j) y ≤ v→v ≤ max (H.word j) y→v∈(.node y l r:BinaryTree Nat)) ∧
      (∀v∈(.node y l r:BinaryTree Nat),v∈(H.atDate i.val).hits→v=y) := by
  obtain ⟨l,r,sub,cl,cr⟩:=lost_firm lost
  obtain ⟨skip,receiver⟩:=next.frozen sub
  let T:=(H.atDate i.val).state
  let t:=Date.paint (Date.initial T) 1 T (H.word i)
  have val {v} (seen:v∈(H.atDate i.val).hits):t v=1:=by
    change (if v∈(H.atDate i.val).hits then (1:Int) else _)=1
    exact ite_eq_left seen
  refine ⟨l,r,sub,skip,?_,?_⟩
  · intro v member lo hi
    have m:v∈T:=by change v∈(H.atDate i.val).state;rw [H.state_agrees];exact seq_member member _ _
    exact Date.interval_subtree sub (IsBST_splay T _ (H.native_bst i.isLt)) receiver .here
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
  let T:=(H.atDate i.val).state
  let post:=splay T (H.word i)
  let t:=Date.paint (Date.initial T) 1 T (H.word i)
  have fy:Date.Firm t post y:=lost_firm ya
  have fz:Date.Firm t post z:=lost_firm zb
  have present : H.word j∈post:=by
    apply Date.next_member.2
    change H.word j∈(H.atDate i.val).state
    rw [H.state_agrees]
    exact seq_member ((H.same _).2 (request_in (H.row_mem j.isLt))) _ _
  have bst:=IsBST_splay T (H.word i) (H.native_bst i.isLt)
  have hit {v} (c:H.Recontact i j v) (firm:Date.Firm t post v) : v∈visited post (H.word j) :=by
    obtain ⟨l,r,sub,_,_⟩:=firm
    exact (hit_root_iff bst present sub).2 ((c.frozen sub).2)
  refine Date.old_firm_date_unique bst present fy fz (hit a fy) (hit b fz) ?_
  change (if y∈(H.atDate i.val).hits then (1:Int) else _)=(if z∈(H.atDate i.val).hits then 1 else _)
  rw [ite_eq_left a.first,ite_eq_left b.first]

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.Recontact.losing_interval
#print axioms SplayLaminar.Mixed.Execution.Recontact.one_loser_per_row_pair
