import SplayLaminar.SparseOwners

/-! Every unrequested numerical rank is represented on the schedule by
one true source. The representation preserves membership in every actual
cell, fixes genuine sources and preserves the order of all ranks. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

theorem own_cell {t : Fin E.dates} {y : Nat} (own : E.Own t y) (i : Fin E.dates) :
    InComponent E.word i y ↔ E.word t∈(E.skeleton.row i.val).tree := by
  refine Iff.trans ?_ (E.skeleton.requested_component_iff (y:=E.word t) i (request_in (E.skeleton.row_mem t.isLt)))
  rcases lt_trichotomy i t with it|eq|ti
  · exact ⟨fun earlier=>common_cell_source it E.skeleton.word_injective earlier own.1,
      fun earlier=>component_nests it earlier own.1⟩
  · subst i
    exact iff_of_true own.1 (component_self _)
  · exact iff_of_false (own.2 i ti) (prior_not_current E.skeleton.word_injective ti)

theorem own_source (i : Fin E.dates) : E.Own i (E.word i) :=
  ⟨component_self _,fun _ it=>prior_not_current E.skeleton.word_injective it⟩

def owner (pos : 0<E.dates) (y : Nat) : Fin E.dates := (E.own_exists (y:=y) pos).choose
def project (pos : 0<E.dates) (y : Nat) := E.word (E.owner pos y)

theorem owner_spec (pos : 0<E.dates) (y : Nat) : E.Own (E.owner pos y) y :=
  (E.own_exists (y:=y) pos).choose_spec

theorem project_cell (pos : 0<E.dates) (i : Fin E.dates) (y : Nat) :
    InComponent E.word i y ↔ E.project pos y∈(E.skeleton.row i.val).tree :=
  E.own_cell (E.owner_spec pos y) i

theorem project_fixed (pos : 0<E.dates) (i : Fin E.dates) : E.project pos (E.word i)=E.word i :=
  congrArg E.word (E.own_unique (E.owner_spec pos (E.word i)) (E.own_source i))

theorem project_color (pos : 0<E.dates) (R : Finset Nat) (y : Nat) :
    color (E.skeleton.forkNames R) y=color (E.skeleton.forkNames R) (E.project pos y) :=
  E.own_color (E.owner_spec pos y) R

theorem owner_intermediate {i : Fin E.dates} {y z : Nat} (own : E.Own i y)
    (between : (y≤z ∧ z≤E.word i) ∨ (E.word i≤z ∧ z≤y)) : E.Own i z := by
  by_cases eq : z=E.word i
  · exact eq ▸ E.own_source i
  have now : InComponent E.word i z := by
    rcases between with ⟨a,b⟩|⟨a,b⟩
    · exact component_convex own.1 (component_self _) a b
    · exact component_convex (component_self _) own.1 a b
  refine ⟨now,?_⟩
  intro t it later
  have piv:=common_cell_source it E.skeleton.word_injective now later
  have req : E.word t∈E.input:=request_in (E.skeleton.row_mem t.isLt)
  apply E.own_blocks own req piv
  rcases lt_or_gt_of_ne (E.skeleton.word_injective.ne it.ne) with low|high
  · have flank:=later.1 i it low
    exact .inr ⟨by rcases between with b|b <;> omega,low⟩
  · have flank:=later.2 i it high
    exact .inl ⟨by rcases between with b|b <;> omega,high⟩

theorem project_mono (pos : 0<E.dates) : Monotone (E.project pos) := by
  intro x y xy
  have ax:=E.owner_spec pos x
  have byy:=E.owner_spec pos y
  let a:=E.owner pos x
  let b:=E.owner pos y
  change E.word a≤E.word b
  by_contra! rev
  have different : a≠b:=fun h=>rev.ne (congrArg E.word h).symm
  by_cases left : E.word b≤y
  · by_cases cover : x≤E.word b
    · have mid:=E.owner_intermediate ax (.inl ⟨cover,rev.le⟩)
      exact different (E.own_unique mid (E.own_source b))
    · have mid:=E.owner_intermediate byy (.inr ⟨Nat.le_of_not_ge cover,xy⟩)
      exact different (E.own_unique ax mid)
  · have order : y≤E.word b:=Nat.le_of_not_ge left
    have mid:=E.owner_intermediate ax (.inl ⟨xy,order.trans rev.le⟩)
    exact different (E.own_unique mid byy)

#print axioms project_cell
#print axioms project_mono
end
end SplayLaminar.Preorder.PartialExecution
