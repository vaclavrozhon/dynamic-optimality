import SplayLaminar.SparsePrimitive
import SplayLaminar.Concrete

/-! Physical cardinal and volume estimates for the original sequence of
successful searches, plus the hierarchy using just one outer-expansion
premise. The physical startup term retains its own coefficient. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayOrdinary SplayTree BinaryTree Finset Classical
noncomputable section
variable (E : PartialExecution)

def visits := ∑i : Fin E.dates,(E.skeleton.sparseHits E.initial i).length

theorem native_cost :
    splay.sequence_cost E.initial E.word+E.dates=E.visits := by
  rw [seq_cost E.word E.initialBST E.present]
  unfold visits
  push_cast
  rfl

theorem probes (D : Finset Nat) : (E.scene D).account.probes≤E.dates := by
  let S:=E.scene D
  have source (z : Nat×Band) (m : z∈S.qcells) :
      z.1<E.dates ∧ z.2=hull D (E.skeleton.row z.1) := by
    obtain ⟨p,pm,rfl⟩:=mem_image.1 m
    have yes:=S.owner_spec pm
    exact ⟨(E.sites_mem.1 (mem_filter.1 pm).1).choose,(E.skeleton.mem_active.1 yes.1).2⟩
  rw [←card_range E.dates]
  apply card_le_card_of_injOn Prod.fst
  · exact fun z zm=>mem_range.2 (source z zm).1
  · intro z zm y ym eq
    exact Prod.ext eq ((source z zm).2.trans ((congrArg (fun t=>hull D (E.skeleton.row t)) eq).trans (source y ym).2.symm))

theorem volume (D : Finset Nat) : (E.scene D).account.volume≤E.visits := by
  let S:=E.scene D
  change (∑_∈S.occupied,1)≤_
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have sub : S.occupied⊆E.skeleton.sparseSites E.initial:=filter_subset _ _
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun i _=>
    card_image_le.trans ((List.toFinset_card_le _).trans (List.length_filter_le ..)))))

theorem retained_at (D : Finset Nat) (a population : Nat)
    (outer : E.visits≤2^a*(population+E.dates+12*E.dates+(E.scene D).account.cost)) (j : Nat) :
    E.visits≤2^(a+1)*population+2^(2*(a+BaseExponent 5 j+4))*
      (E.dates+12*E.dates+(D.card+1)*SplayLaminar.row j (2*D.card+1)) :=
  (E.scene D).retained (E.native_primitive D) a population E.dates (12*E.dates) D.card E.visits
    (le_refl _) (E.probes D) (E.scene_partners D) (E.volume D) outer j

#print axioms retained_at
#print axioms native_cost
end
end SplayLaminar.Preorder.PartialExecution
