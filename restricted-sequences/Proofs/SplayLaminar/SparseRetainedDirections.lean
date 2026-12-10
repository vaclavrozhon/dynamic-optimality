import SplayLaminar.SparseRetainedLive

/-! Real external contacts fix the direction of the surviving retained arm,
even when its contacted key is missing from the traversal tree. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset Classical
noncomputable section
variable (E:PartialExecution) (pos:0<E.dates)

def RightWitness (R:Finset Nat) (c:Nat) (u:Fin E.dates) :=
    c<color (E.skeleton.forkNames R) (E.word u) ∧ ∃y,Live E pos R c u.val y ∧ y∈RealPath E u
def LeftWitness (R:Finset Nat) (c:Nat) (u:Fin E.dates) :=
    color (E.skeleton.forkNames R) (E.word u)<c ∧ ∃y,Live E pos R c u.val y ∧ y∈RealPath E u

theorem next_right {R:Finset Nat} (closed:E.skeleton.Closed R) {c t:Nat} {u:Fin E.dates}
    (wit:RightWitness E pos R c u) (own:t∈E.skeleton.atomOwners R c) (early:t≤u.val) :
    (∃z∈R,z∈(E.skeleton.row t).right) ∧ ∀z∈R,z∉(E.skeleton.row t).left := by
  obtain ⟨above,y,live,hit⟩:=wit
  obtain ⟨keep,col⟩:=mem_filter.1 own
  have strict : t < u.val := by apply lt_of_le_of_ne early;intro eq;subst t;exact above.ne' col
  have observed:=retained_row E pos closed live hit
  have under:=after_own E pos closed keep strict (col ▸ live) hit
  have grow:(E.skeleton.row t).key<E.word u:=lt_of_not_ge (fun rev=>above.not_ge ((color_mono _ rev).trans_eq col))
  have side:=(E.skeleton.source_side (mem_range.1 (mem_filter.1 keep).1) (under.key_mem (request_key _))).2.1 grow
  have right:∃z∈R,z∈(E.skeleton.row t).right:=⟨_,(mem_filter.1 observed).2,side⟩
  exact ⟨right,fun z zm left=>E.skeleton.observed_own_nonfork own strict live ⟨(mem_filter.1 keep).2,⟨z,zm,left⟩,right⟩⟩

theorem next_left {R:Finset Nat} (closed:E.skeleton.Closed R) {c t:Nat} {u:Fin E.dates}
    (wit:LeftWitness E pos R c u) (own:t∈E.skeleton.atomOwners R c) (early:t≤u.val) :
    (∃z∈R,z∈(E.skeleton.row t).left) ∧ ∀z∈R,z∉(E.skeleton.row t).right := by
  obtain ⟨below,y,live,hit⟩:=wit
  obtain ⟨keep,col⟩:=mem_filter.1 own
  have strict : t < u.val := by apply lt_of_le_of_ne early;intro eq;subst t;exact below.ne col
  have observed:=retained_row E pos closed live hit
  have under:=after_own E pos closed keep strict (col ▸ live) hit
  have less:E.word u<(E.skeleton.row t).key:=lt_of_not_ge (fun rev=>below.not_ge (col ▸ color_mono _ rev))
  have side:=(E.skeleton.source_side (mem_range.1 (mem_filter.1 keep).1) (under.key_mem (request_key _))).1.1 less
  have left:∃z∈R,z∈(E.skeleton.row t).left:=⟨_,(mem_filter.1 observed).2,side⟩
  exact ⟨left,fun z zm right=>E.skeleton.observed_own_nonfork own strict live ⟨(mem_filter.1 keep).2,left,⟨z,zm,right⟩⟩⟩

theorem follows_right {R:Finset Nat} (closed:E.skeleton.Closed R) {c s y:Nat} {u i:Fin E.dates}
    (wit:RightWitness E pos R c u) (own:s∈E.skeleton.atomOwners R c) (su:s≤u.val) (si:s < i.val)
    (live:Live E pos R c i.val y) (hit:y∈RealPath E i) : c≤color (E.skeleton.forkNames R) (E.word i) := by
  obtain ⟨_,empty⟩:=next_right E pos closed wit own su
  obtain ⟨kept,col⟩:=mem_filter.1 own
  have real:=retained_row E pos closed live hit
  have under:=after_own E pos closed kept si (col ▸ live) hit
  have cmp:=E.skeleton.source_side (mem_range.1 (mem_filter.1 kept).1) (under.key_mem (request_key _))
  have le:(E.skeleton.row s).key≤E.word i:=not_lt.1 (fun lt=>empty _ (mem_filter.1 real).2 (cmp.1.1 lt))
  exact col ▸ color_mono _ le

theorem follows_left {R:Finset Nat} (closed:E.skeleton.Closed R) {c s y:Nat} {u i:Fin E.dates}
    (wit:LeftWitness E pos R c u) (own:s∈E.skeleton.atomOwners R c) (su:s≤u.val) (si:s < i.val)
    (live:Live E pos R c i.val y) (hit:y∈RealPath E i) : color (E.skeleton.forkNames R) (E.word i)≤c := by
  obtain ⟨_,empty⟩:=next_left E pos closed wit own su
  obtain ⟨kept,col⟩:=mem_filter.1 own
  have real:=retained_row E pos closed live hit
  have under:=after_own E pos closed kept si (col ▸ live) hit
  have cmp:=E.skeleton.source_side (mem_range.1 (mem_filter.1 kept).1) (under.key_mem (request_key _))
  have le:E.word i≤(E.skeleton.row s).key:=not_lt.1 (fun lt=>empty _ (mem_filter.1 real).2 (cmp.2.1 lt))
  exact (color_mono _ le).trans_eq col

#print axioms next_right
#print axioms follows_left
end
end SplayLaminar.Preorder.PartialExecution.Retained
