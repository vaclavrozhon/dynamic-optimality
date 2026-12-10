import SplayLaminar.RetainedColorPool

/-! Every original preorder subtree has one half-open interval of actual
execution dates. At those dates every fresh physical contact stays in it. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

private theorem subtree_slice {Q T : BinaryTree Nat} (sub : WholeSubtree Q T) :
    ∃L U:List Request, requests T=L++(requests Q++U) := by
  induction sub with
  | root => exact ⟨[],[],by simp⟩
  | @left k l r _ ih =>
    obtain ⟨L,U,eq⟩:=ih
    exact ⟨⟨k,l,r⟩::L,U++requests r,by simp [requests,eq,List.append_assoc]⟩
  | @right k l r _ ih =>
    obtain ⟨L,U,eq⟩:=ih
    exact ⟨⟨k,l,r⟩::(requests l++L),U,by simp [requests,eq,List.append_assoc]⟩

private theorem subtree_window_rows {Q : BinaryTree Nat} (sub : WholeSubtree Q H.input) :
    ∃a b:Fin (H.dates+1), a≤b ∧ ∀i:Fin H.dates, i∈during a b ↔ H.row i∈requests Q := by
  obtain ⟨L,U,eq⟩ := subtree_slice sub
  have seq : H.events.map Event.request = L++(requests Q++U) := (trace_keys ..).trans eq
  have size : H.dates=L.length+(requests Q).length+U.length := by
    simpa [dates,List.length_append,Nat.add_assoc] using congrArg List.length seq
  let a : Fin (H.dates+1) := ⟨L.length, by omega⟩
  let b : Fin (H.dates+1) := ⟨L.length+(requests Q).length, by omega⟩
  have mid (j:Nat) (mem:j<(requests Q).length) : H.row (L.length+j)=(requests Q)[j] := by
    have bound : L.length+j<H.dates := by omega
    have atJ := congrArg (fun (rs:List Request)=>rs[L.length+j]?) seq
    simp only [List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some,
      List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getElem?_append_left mem,List.getElem?_eq_getElem mem,Option.some.injEq] at atJ
    simpa [row,H.at_eq bound] using atJ
  refine ⟨a,b,by change L.length≤L.length+(requests Q).length;omega,?_⟩
  intro i
  rw [during_mem]
  change (L.length ≤ (i.val) ∧ (i.val) < L.length+(requests Q).length) ↔ _
  constructor
  · rintro ⟨lo,hi⟩
    have inside : i.val-L.length < (requests Q).length := by omega
    have ind : L.length+(i.val-L.length)=i.val := by omega
    have here := (mid _ inside).symm ▸ List.getElem_mem (l:=requests Q) inside
    rw [ind] at here
    exact here
  · intro found
    obtain ⟨j,limit,eqKey⟩ := List.getElem_of_mem found
    have time := H.row_injective (show L.length+j<H.dates by omega) i.isLt (congrArg Request.key ((mid j limit).trans eqKey))
    omega

theorem subtree_row_mem {Q : BinaryTree Nat} (sub : WholeSubtree Q H.input) (i : Fin H.dates) :
    H.row i∈requests Q ↔ H.word i∈Q := by
  refine ⟨request_in,?_⟩
  intro inside
  obtain ⟨q,qm,key⟩ := key_in_requests inside
  obtain ⟨L,U,eq⟩ := subtree_slice sub
  have all : q∈requests H.input := by rw [eq];exact List.mem_append_right _ (List.mem_append_left _ qm)
  exact (H.request_unique (H.row_mem i.isLt) all key.symm).symm ▸ qm

theorem subtree_window {Q : BinaryTree Nat} (sub : WholeSubtree Q H.input) :
    ∃a b:Fin (H.dates+1), a≤b ∧ ∀i:Fin H.dates, i∈during a b ↔ H.word i∈Q := by
  obtain ⟨a,b,ab,when⟩ := H.subtree_window_rows sub
  exact ⟨a,b,ab,fun i=>(when i).trans (H.subtree_row_mem sub i)⟩

theorem subtree_fresh {Q : BinaryTree Nat} (sub : WholeSubtree Q H.input) {i : Fin H.dates}
    (inside:H.word i∈Q) {y:Nat} (hit:y∈H.freshNames i) : y∈Q :=
  (request_branch ((H.subtree_row_mem sub i).2 inside)).key_mem ((H.mem_fresh i.isLt).1 hit).2

#print axioms subtree_window
#print axioms subtree_fresh
end
end SplayLaminar.Preorder.Execution
