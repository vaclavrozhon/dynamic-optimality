import SplayLaminar.SparseMarkedCost
import SplayLaminar.SparseDiagonalRank

/-! Unconditional native traversal bound for an arbitrary requested
subdictionary. The startup term is the static path footprint; its
coefficient is independent of the query hierarchy. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayOrdinary SplayTree BinaryTree Finset Classical Solution.Ackermann
noncomputable section
variable (E : PartialExecution)

def requested := (univ : Finset (Fin E.dates)).image E.word

theorem requested_card : E.requested.card=E.dates := by
  rw [requested,card_image_of_injective _ E.skeleton.word_injective,card_univ,Fintype.card_fin]

theorem marked_retained (j : Nat) :
    E.visits≤32*E.support.card + 2^(2*(4+BaseExponent 5 j+4))*
      (13*E.dates+(E.dates+1)*SplayLaminar.row j (2*E.dates+1)) := by
  have marked (i : Fin E.dates) : E.word i∈E.requested:=mem_image_of_mem _ (mem_univ _)
  have real (d : Nat) (m : d∈E.requested) : d∈E.input := by
    obtain ⟨i,_,rfl⟩:=mem_image.1 m
    exact request_in (E.skeleton.row_mem i.isLt)
  have bound:=E.retained_at E.requested 4 E.support.card (E.marked_expansion _ marked real) j
  rw [E.requested_card] at bound
  convert bound using 2; ring

theorem sparse_preorder_visits :
    E.visits ≤ 32*E.support.card+2^(64*alpha0 (2*E.dates+1))*E.dates := by
  by_cases non : 0<E.dates
  · let x:=2*E.dates+1
    let j:=rank x
    let u:=alpha0 x
    have pos : 1≤u:=(positive_diagonal x).1
    have index : j+1≤u:=(positive_diagonal x).2
    let power:=2*(4+BaseExponent 5 j+4)
    have exp : power+8≤64*u:=by dsimp [power,BaseExponent];omega
    have bound:=E.marked_retained j
    change E.visits≤32*E.support.card+2^power*(13*E.dates+(E.dates+1)*SplayLaminar.row (rank x) x) at bound
    rw [rank_spec] at bound
    have coeff : 13*E.dates+(E.dates+1)*cutoff≤256*E.dates:=by change _+_*64≤_;omega
    apply bound.trans
    apply Nat.add_le_add_left
    calc
      _ ≤ 2^power*(256*E.dates) := Nat.mul_le_mul_left _ coeff
      _ = 2^(power+8)*E.dates := by rw [pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exp)
  · have zero:=Nat.eq_zero_of_not_pos non
    have noDates : IsEmpty (Fin E.dates) := ⟨fun i=>by have:=i.isLt;omega⟩
    simp [visits]

theorem sparse_preorder_rotations :
    splay.sequence_cost E.initial E.word+E.dates ≤
      (32*E.support.card+2^(64*alpha0 (2*E.dates+1))*E.dates : Nat) := by
  rw [E.native_cost]
  exact_mod_cast E.sparse_preorder_visits

#print axioms sparse_preorder_rotations
end
end SplayLaminar.Preorder.PartialExecution
