import SplayLaminar.RetainedLocal
import SplayLaminar.SparseContacts

namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayLaminar.Preorder.Retained
noncomputable section
variable (E : PartialExecution)

def dateSet (U : Tree) : Finset (Fin E.dates) :=
  univ.filter fun i => E.word i ∈ keys U

def sites (U : Tree) (D : Finset Nat) :=
  ∑i∈dateSet E U, ((E.names i).image (color D)).card

def partners (U : Tree) :=
  ∑i∈dateSet E U, ∑y∈E.names i, E.fee (i.val,y)

def units (U : Tree) := ∑i∈dateSet E U, (E.names i).card

theorem dateSet_card (U : Tree) : (dateSet E U).card ≤ (keys U).card :=
  card_le_card_of_injOn E.word (fun _ im => (mem_filter.1 im).2)
    (fun _ _ _ _ eq => E.skeleton.word_injective eq)

end
end SplayLaminar.Preorder.PartialExecution.Retained
