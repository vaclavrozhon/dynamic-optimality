import SplayTraversal.ActualComponents

/-! Chronological cells on an incomplete preorder. The target of a hit
may be unrequested and may never acquire a date. -/
namespace SplayTraversal.Physical
open BinaryTree SplayTree SplayOrdinary
variable {m : Nat} {w : Fin m → Nat}

theorem component_self (i : Fin m) : InComponent w i (w i) :=
  ⟨fun _ _ h=>h, fun _ _ h=>h⟩

theorem component_convex {i : Fin m} {a b y : Nat}
    (aIn : InComponent w i a) (bIn : InComponent w i b) (ay : a≤y) (yb : y≤b) :
    InComponent w i y :=
  ⟨fun j ji lt=>(aIn.1 j ji lt).trans_le ay,
   fun j ji lt=>yb.trans_lt (bIn.2 j ji lt)⟩

/-- If a later pivot belongs to this cell, all of its cell does. -/
theorem component_nests {i t : Fin m} (it : i<t) (source : InComponent w i (w t))
    {y : Nat} (atT : InComponent w t y) : InComponent w i y :=
  ⟨fun j ji lt=>atT.1 j (ji.trans it) (source.1 j ji lt),
   fun j ji lt=>atT.2 j (ji.trans it) (source.2 j ji lt)⟩

/-- Open cells sharing any physical name are nested, independently
of the physical tree or the order in which the pivots were requested. -/
theorem common_cell_source {i t : Fin m} (it : i<t) (inj : Function.Injective w)
    {y : Nat} (now : InComponent w i y) (later : InComponent w t y) :
    InComponent w i (w t) := by
  constructor
  · intro u ui low
    apply lt_of_not_ge
    intro off
    rcases off.eq_or_lt with eq|small
    · exact (ui.trans it).ne (inj eq.symm)
    · exact (now.1 u ui low).not_gt (later.2 u (ui.trans it) small)
  · intro u ui high
    apply lt_of_not_ge
    intro off
    rcases off.eq_or_lt with eq|big
    · exact (ui.trans it).ne (inj eq)
    · exact (now.2 u ui high).not_gt (later.1 u (ui.trans it) big)

/-- An actual physical search entering any rank of a future component
must already be on its chain of containing components. -/
theorem hit_future_component {T : BinaryTree Nat} (bst : T.IsBST)
    (present : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w)
    {i t : Fin m} (it : i<t) {y : Nat} (atT : InComponent w t y)
    (hit : y∈visited (splaySeq T w i.castSucc) (w i)) : InComponent w i (w t) := by
  refine ⟨fun j ji below=>past_lower_safe w av distinct ji it.le below,?_⟩
  intro j ji above
  apply lt_of_le_of_ne
  · apply le_of_not_gt
    intro past
    exact upper_block w bst present av ji above (atT.1 j (ji.trans it) past) hit
  · exact fun eq=>(ji.trans it).ne (distinct eq).symm

theorem contained_future_hits {T : BinaryTree Nat} (bst : T.IsBST)
    (present : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w)
    {i t : Fin m} (it : i<t) {y : Nat} (atT : InComponent w t y)
    (hit : y∈visited (splaySeq T w i.castSucc) (w i)) :
    InComponent w i y :=
  component_nests it (hit_future_component bst present av distinct it atT hit) atT

/-- One still-live rank at the last date certifies the whole virgin
interval, including passive names never requested anywhere in the word. -/
theorem virgin_cell_at_end {t : Fin m} {lo hi x : Nat} (start : lo≤x) (finish : x≤hi)
    (known : InComponent w t x) (virgin : ∀j : Fin m,j<t → w j<lo ∨ hi<w j)
    {y : Nat} (low : lo≤y) (high : y≤hi) : InComponent w t y := by
  constructor
  · intro j jt jw
    have below:=known.1 j jt jw
    rcases virgin j jt with yes|no <;> omega
  · intro j jt jw
    have above:=known.2 j jt jw
    rcases virgin j jt with yes|no <;> omega

#print axioms hit_future_component
end SplayTraversal.Physical
