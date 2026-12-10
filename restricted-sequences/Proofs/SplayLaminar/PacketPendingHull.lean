import SplayLaminar.PacketBurial

/-! Physical roots on a contracting interval of candidates for their first
different-color near match. Interior names may never have such a match. -/
namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
noncomputable section
namespace Sweep
variable {n hi : Nat} (H : Sweep n hi) {f : Nat → Nat}

private theorem origin_color {T : Tree} {a b : Nat}
    (same : origin T f a = origin T f b) : f a = f b :=
  Nat.succ.inj (congrArg Prod.snd same)

private theorem flanked {R : Finset Nat} {a y b z : Nat} (mono : Monotone f)
    (ay : a < y) (yb : y < b) (low : a ∈ R) (high : b ∈ R)
    (same : f a = f b) (neighbor : Neighbors R y z) : f y = f z := by
  obtain ⟨_, _, diff, gap⟩ := neighbor
  have ya := mono ay.le
  have yb' := mono yb.le
  by_cases za : z < a
  · exact False.elim (gap a low (by omega))
  by_cases bz : b < z
  · exact False.elim (gap b high (by omega))
  have left := mono (Nat.le_of_not_gt za)
  have right := mono (Nat.le_of_not_gt bz)
  omega

/-- At any intermediate date, no quiet physical name between two still
pending candidates of one initial packet has already crossed. -/
theorem span_no_cross (mono : Monotone f) (one : H.Singles f)
    {a y b : Nat} {ta tb i : Fin n} (lo : H.First f a ta) (hi' : H.First f b tb)
    (same : origin (H.state 0) f a = origin (H.state 0) f b)
    (ay : a ≤ y) (yb : y ≤ b) (ia : i < ta) (ib : i < tb)
    (quiet : ∀j, y ∉ (H.step j).resetsAt f) : ¬ (H.step i).Cross f y := by
  classical
  intro cross
  rcases ay.eq_or_lt with eq | ay
  · exact lo.fresh i ia (eq ▸ cross)
  rcases yb.eq_or_lt with eq | yb
  · exact hi'.fresh i ib (eq ▸ cross)
  have actual := ((H.step i).cross_survives_free (H.ordered _) f cross).1
  have y0 := ((H.inventory _ _).1 actual).1
  have member : y ∈ H.quietCrosses f := mem_filter.2
    ⟨List.mem_toFinset.2 y0, ⟨i,cross⟩,quiet⟩
  obtain ⟨t, first⟩ := H.quiet_has_first member
  have ti : t ≤ i := by
    by_contra! after
    exact first.fresh i after cross
  have mid := origin_convex H.init mono (Finset.Subset.refl _)
    a (lo.external H mono one) y (first.external H mono one) b (hi'.external H mono one)
    ay.le yb.le same
  have left := first.together H mono one lo mid (ti.trans ia.le)
  have right := first.together H mono one hi' (mid.trans same) (ti.trans ib.le)
  obtain ⟨z, adj, dif⟩ := (H.step t).cross_neighbor (H.ordered _) f first.hit
  exact dif (flanked mono ay yb left right (origin_color same) adj)

theorem quiet_active_external (mono : Monotone f) (one : H.Singles f)
    {y : Nat} {t : Fin n} (seen : y ∈ (H.step t).roots)
    (noSource : (H.step t).source ≠ some y)
    (fresh : ∀ i < t, ¬ (H.step i).Cross f y)
    (quiet : ∀ j, y ∉ (H.step j).resetsAt f) : y ∈ externalNames (H.state 0) f := by
  obtain ⟨live, hot⟩ := (H.step t).active_data (H.ordered _) f seen noSource
  have pre := H.pre_of_hot f live hot fresh quiet (one.weak H mono) le_rfl
  have released := pre.symm.trans hot
  refine mem_filter.2 ⟨List.mem_toFinset.2 ((H.inventory _ _).1 live).1,?_⟩
  cases edge : smaller y none (H.state 0) with
  | none => simp [origin,edge,boundCode]
  | some a =>
    have lower := mono (smaller_lt (H.state 0) none (by simp) a edge).le
    have diff : f a ≠ f y := by
      intro eq
      simp [starts,current,edge,tag,eq,Tag.drop] at released
    simp [origin,edge,boundCode]
    omega

/-- When this packet bills a candidate at date s, every physical near
root in its still-pending hull at a later date t was already a root at s.
The right hand side contains the actual dictionary names, including all
members that will never experience a different-color near match. -/
theorem span_root_before (mono : Monotone f) (one : H.Singles f)
    {a b x y : Nat} {ta tb s t : Fin n} (lo : H.First f a ta) (hi' : H.First f b tb)
    (billing : H.First f x s) (packet : origin (H.state 0) f x = origin (H.state 0) f a)
    (same : origin (H.state 0) f a = origin (H.state 0) f b)
    (ay : a ≤ y) (yb : y ≤ b) (st : s ≤ t) (ta' : t ≤ ta) (tb' : t ≤ tb)
    (quiet : ∀j, y ∉ (H.step j).resetsAt f) (noSource : (H.step t).source ≠ some y)
    (seen : y ∈ (H.step t).roots) : y ∈ (H.step s).roots := by
  have fresh : ∀i<t, ¬(H.step i).Cross f y := fun i it =>
    H.span_no_cross mono one lo hi' same ay yb (it.trans_le ta') (it.trans_le tb') quiet
  have yExt := H.quiet_active_external mono one seen noSource fresh quiet
  have mid := origin_convex H.init mono (Finset.Subset.refl _)
    a (lo.external H mono one) y yExt b (hi'.external H mono one) ay yb same
  obtain ⟨live, hot⟩ := (H.step t).active_data (H.ordered _) f seen noSource
  have ypre := H.pre_of_hot f live hot fresh quiet (one.weak H mono) st
  have xpre := H.first_pre f billing.hit billing.fresh billing.quiet (one.weak H mono) le_rfl
  have xhot := ((H.step s).cross_survives_free (H.ordered _) f billing.hit).2
  have inv := (H.inventory _ _).1 live
  have earlier := (H.inventory s.succ y).2
    ⟨inv.1,(H.floor_mono (show s.succ ≤ t.succ from Nat.succ_le_succ st)).trans inv.2⟩
  have released := release_together H.init mono ((H.inventory _ _).1 (billing.live H le_rfl)).1
    inv.1 (one s _ ((H.step s).cross_source f billing.hit)) (packet.trans mid.symm) (xpre.symm.trans xhot)
  exact (H.step s).roots_of_free (H.ordered _) f billing.hit earlier (ypre.trans released)

/-- Every true loser in the earlier pending span is absent from a later
pending span, even when it is selected in a still later row. -/
theorem span_root_did_not_lose (mono : Monotone f) (one : H.Singles f)
    {a b y : Nat} {ta tb s t : Fin n} (lo : H.First f a ta) (hi' : H.First f b tb)
    (same : origin (H.state 0) f a = origin (H.state 0) f b)
    (ay : a ≤ y) (yb : y ≤ b) (st : s < t) (ta' : t ≤ ta) (tb' : t ≤ tb)
    (quiet : ∀j, y ∉ (H.step j).resetsAt f) (noSource : (H.step t).source ≠ some y)
    (seen : y ∈ (H.step t).roots) : ¬ (H.step s).Loses y := by
  intro loss
  have fresh := H.span_no_cross mono one lo hi' same ay yb (st.trans_le ta') (st.trans_le tb') quiet
  have buried := (H.step s).buried_of_loss (H.ordered _) f loss fresh
  obtain ⟨live,hot⟩ := (H.step t).active_data (H.ordered _) f seen noSource
  have inv := (H.inventory _ _).1 live
  have prev (i : Fin n) (bound : i ≤ t) : y ∈ (H.state i.succ).inorder :=
    (H.inventory _ _).2 ⟨inv.1,(H.floor_mono (show i.succ ≤ t.succ from Nat.succ_le_succ bound)).trans inv.2⟩
  have warm : current f y (H.state t.castSucc) ≠ .internal := by
    intro bad
    have tag := (H.step t).at_tag (H.ordered _) (H.real_floor _) f live (one.weak H mono _)
    rw [hot,bad] at tag
    cases tag
  have backwards : Antitone (fun j : Fin (n+1) =>
      j ≤ t.castSucc ∧ current f y (H.state j) ≠ .internal) := by
    apply Fin.antitone_iff_succ_le.2
    intro i next
    refine ⟨(show i.castSucc ≤ i.succ from Nat.le_succ _).trans next.1,?_⟩
    intro bad
    have it : i ≤ t := Nat.le_of_lt next.1
    exact next.2 ((H.step i).hold_internal (H.ordered _) (H.real_floor _) f (one.weak H mono _)
      (prev i it) bad (quiet i))
  exact (backwards (show s.succ ≤ t.castSucc from st) ⟨le_rfl,warm⟩).2 buried

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.span_no_cross
#print axioms SplayLaminar.Packet.Sweep.span_root_before

#print axioms SplayLaminar.Packet.Sweep.span_root_did_not_lose
