import SplayLaminar.LossSubtree

/-! Time and rank exclusivity for genuine losing-frame transfers on the original traversal. -/
namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
variable {H : Execution}

theorem Recontact.same_gap {i j k l : Fin H.dates} {y t : Nat}
    (a : H.Recontact i j y) (b : H.Recontact k l y)
    (hi : i.val < t) (hj : t ≤ j.val) (hk : k.val < t) (hl : t ≤ l.val) :
    i = k ∧ j = l := by
  have ik : i = k := by
    rcases lt_trichotomy i k with before | eq | after
    · exact False.elim (a.missed k before (show k < j from hk.trans_le hj) b.first)
    · exact eq
    · exact False.elim (b.missed i after (show i < l from hi.trans_le hl) a.first)
  subst k
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j l with before | eq | after
  · exact False.elim (b.missed j a.lt before a.second)
  · exact eq
  · exact False.elim (a.missed l b.lt after b.second)

/-- Every original key between a sleeping losing key and its actual next *request*
is inaccessible on every intermediate scan, including as a non-source frame. -/
theorem Recontact.sleeping_cone {i j t : Fin H.dates} {z y : Nat}
    (nx : H.Recontact i j z) (los : H.Lost i z) (it : i < t) (tj : t < j)
    (lo : min (H.word j) z ≤ y) (hi : y ≤ max (H.word j) z) :
    y ∉ (H.atDate t.val).hits := by
  intro seen
  obtain ⟨l,r,sub,prior,interval,_⟩ := nx.losing_interval los
  let B : BinaryTree Nat := .node z l r
  have initial (s : Fin H.dates) : H.word s ∈ H.initial :=
    (H.same _).2 (request_in (H.row_mem s.isLt))
  have start : WholeSubtree B (splaySeq H.initial H.word i.succ) := by
    rw [splaySeq_succ, ← H.state_agrees i]
    exact sub
  have current : WholeSubtree B (H.atDate t.val).state := by
    rw [H.state_agrees t]
    exact seq_frozen H.word H.initialBST initial i.succ t.castSucc it start
      (fun s hs st => prior s hs (st.trans tj))
  exact no_hit_whole (H.native_bst t.isLt) (H.native_has t.isLt) current
    (prior t it tj) (interval y ((H.same _).2 (H.on_input t.isLt seen)) lo hi) seen

/-- No other cohit at the issuing row can lie between a losing target and
the source of its next contact. -/
theorem Recontact.donor_cone {i j : Fin H.dates} {z y : Nat}
    (nx : H.Recontact i j z) (los : H.Lost i z)
    (seen : y ∈ (H.atDate i.val).hits)
    (lo : min (H.word j) z ≤ y) (hi : y ≤ max (H.word j) z) : y=z := by
  obtain ⟨_,_,_,_,interval,clean⟩ := nx.losing_interval los
  exact clean _ (interval _ ((H.same _).2 (H.on_input i.isLt seen)) lo hi) seen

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
    (touch : y ∈ (H.atDate t.val).hits) :
    (H.word j ≤ h → h ≤ y → x < y) ∧ (h ≤ H.word j → y ≤ h → y < x) := by
  constructor <;> intro c d <;> by_contra! bad
  · exact a.sleeping_cone la it tj (by omega) (by omega) touch
  · exact a.sleeping_cone la it tj (by omega) (by omega) touch
end
end SplayLaminar.Preorder.Execution
#print axioms SplayLaminar.Preorder.Execution.Recontact.sleeping_cone
