import Splay.ReceiptSlabs

/-! Target-sensitive occupancy on selected postdeath rows. In each gap cut
out by these rows, first occurrences are charged to individual promotions.
At most k+1 previously seen names can recur on the same later row. -/
namespace DequeSplay
open DequeMatrix DequeHorizontal
namespace Trace
namespace ReceiptRows

variable {H : Trace} {k K : Nat}

noncomputable def repeated (L : H.ReceiptRows k K) (J : TimeSlabs) (R : Nat → Nat)
    (r : Nat) (e : H.Receipt) : Bool := by
  classical exact decide (∃ i < r, R i < e.donor ∧
    ∃ x ∈ L.entries (R i), x.target = e.target ∧ J.index x.date = J.index e.date)

theorem repeated_iff {L : H.ReceiptRows k K} {J : TimeSlabs} {R : Nat → Nat}
    {r : Nat} {e : H.Receipt} : L.repeated J R r e ↔
    ∃ i < r, R i < e.donor ∧
      ∃ x ∈ L.entries (R i), x.target = e.target ∧ J.index x.date = J.index e.date := by
  classical simp [repeated]

/-- The later target y is physically larger than the earlier repeated x.
Their two promotion dates precede the earlier selected donor row. -/
theorem other_straddles {x y : H.Receipt} (names : x.target < y.target)
    (alive : y.donor < x.target) (rows : x.donor < y.donor)
    (old : y.date < x.donor) : x.donor < y.acquire := by
  have valid := y.valid
  have after := x.target_after
  have dx := x.tagOnCapture.1
  have bx := x.before
  have xy : x.date < y.date := by
    rcases Nat.lt_trichotomy x.date y.date with h | eq | h
    · exact h
    · have l := x.far
      have m := y.far
      rw [eq] at l
      cases a : H.op y.date <;> simp [a, Op.Far] at l m <;> omega
    · have reverse := H.below_later_tag (by omega : y.donor+1 ≤ H.n) y.tagOnRelease h
        (by omega) x.tagOnCapture.2.1 (by omega) y.released
      omega
  exact receipt_straddles x y rows xy old alive

private theorem split_len (xs : List α) (f : α → Bool) :
    (xs.filter f).length+(xs.filter (fun e=>!(f e))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases h : f a <;> simp [h] <;> omega

private theorem least_name (xs : List α) (key : α → Nat) (ne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, key x ≤ key y := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    by_cases empty : rest = []
    · subst rest; exact ⟨a,by simp,by simp⟩
    · obtain ⟨q,hq,least⟩ := ih empty
      by_cases le : key a ≤ key q
      · refine ⟨a,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · omega
        · exact Nat.le_trans le (least y m)
      · refine ⟨q,by simp [hq],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · omega
        · exact least y m

def inSlab (J : TimeSlabs) (j : Nat) (e : H.Receipt) : Bool := J.index e.date == j

/-- Each selected donor death is an actual cut in the slab partition. -/
def CutsRows (J : TimeSlabs) (R : Nat → Nat) (r : Nat) : Prop :=
  ∀ i < r, ∀ t u, t < R i → J.index t = J.index u → u < R i

theorem cell_repeats (L : H.ReceiptRows k K) (J : TimeSlabs) (R : Nat → Nat) (r i j : Nat)
    (cuts : CutsRows J R r)
    (unique : ((L.entries (R i)).map Receipt.target).Nodup) :
    (((L.entries (R i)).filter (inSlab J j)).filter (L.repeated J R r)).length ≤ k+1 := by
  classical
  let row := L.entries (R i)
  let ys := (row.filter (inSlab J j)).filter (L.repeated J R r)
  change ys.length ≤ k+1
  by_cases empty : ys=[]
  · simp [empty]
  obtain ⟨v,mv,minimum⟩ := least_name ys Receipt.target empty
  have member (z : H.Receipt) (m : z∈ys) : z∈row ∧ J.index z.date=j ∧ L.repeated J R r z := by
    obtain ⟨cell,seen⟩ := List.mem_filter.mp m
    obtain ⟨entry,slab⟩ := List.mem_filter.mp cell
    exact ⟨entry,by simpa [inSlab] using slab,seen⟩
  have vm := member v mv
  obtain ⟨a,ha,early,x,mx,same,window⟩ := repeated_iff.mp vm.2.2
  have rowx := L.owner _ _ mx
  have rowv := L.owner _ _ vm.1
  have datex := x.tagOnCapture.1
  have prior := x.before
  have live := v.target_after
  let isMin := fun (e : H.Receipt) => e.target == v.target
  let eqs := ys.filter isMin
  let more := ys.filter (fun e => !(isMin e))
  have sub : ys.Sublist row := (List.filter_sublist ..).trans (List.filter_sublist ..)
  have nameOrder : ys.Pairwise (fun a b => a.target ≠ b.target) :=
    (List.pairwise_map.mp unique).sublist sub
  have eqNames : (eqs.map Receipt.target).Nodup := List.pairwise_map.mpr (nameOrder.filter _)
  have eqSub : eqs.map Receipt.target ⊆ [v.target] := by
    intro z h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    have sameKey := (List.mem_filter.mp he).2
    simpa [isMin] using sameKey
  have eqCount := eqNames.length_le_of_subset eqSub
  simp only [List.length_map, List.length_singleton] at eqCount
  have others : more ⊆ L.straddlers (R i) x.donor := by
    intro y hy
    obtain ⟨ym,ne⟩ := List.mem_filter.mp hy
    have fields := member y ym
    have right := L.owner _ _ fields.1
    have low := minimum y ym
    have neq : y.target ≠ v.target := by simpa [isMin] using ne
    have old := cuts a ha x.date y.date (by omega) (by omega)
    have after := other_straddles (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega)
    exact List.mem_filter.mpr ⟨fields.1, by simp; omega⟩
  have distinct : more.Nodup := (nameOrder.filter _).imp (fun h eq=>h (congrArg Receipt.target eq))
  have count := Nat.le_trans (distinct.length_le_of_subset others) (L.straddlers_le (R i) x.donor)
  have split : eqs.length+more.length=ys.length := split_len _ _
  omega

end ReceiptRows
end Trace
end DequeSplay
