import Geometry.SplitPreferred

/-! The Horton–Strahler bound and the complete binary topological obstruction
for any ordered binary search tree, including trees with unary vertices. -/
namespace DequeSplit
namespace Tree

def heavy : Tree → Tree
  | .nil => .nil
  | .node l s _ r => .node l.heavy s (decide (l.strahler≤r.strahler)) r.heavy

@[simp] theorem heavy_size (T : Tree) : T.heavy.size=T.size := by
  induction T with
  | nil => rfl
  | node l s d r ih jh => simp [heavy,size,ih,jh]

@[simp] theorem heavy_times (T : Tree) : T.heavy.times=T.times := by
  induction T with
  | nil => rfl
  | node l s d r ih jh => simp [heavy,times,ih,jh]

@[simp] theorem heavy_ordered (T : Tree) : T.heavy.ordered↔T.ordered := by
  induction T with
  | nil => rfl
  | node l s d r ih jh => simp [heavy,ordered,ih,jh]

@[simp] theorem heavy_cost (T : Tree) (xs : List Int) : T.heavy.cost xs=T.cost xs := by
  induction T generalizing xs with
  | nil => rfl
  | node l s d r ih jh => simp [heavy,cost,ih,jh]

theorem left_rank_le (l r : Tree) (s : Int) (d : Bool) : l.strahler≤(node l s d r).strahler := by
  simp only [strahler]; split <;> omega

theorem right_rank_le (l r : Tree) (s : Int) (d : Bool) : r.strahler≤(node l s d r).strahler := by
  simp only [strahler]; split <;> omega

theorem rank_node_pos (l r : Tree) (s : Int) (d : Bool) : 0<(node l s d r).strahler := by
  simp only [strahler]; split <;> omega

/-- Each light edge costs at most one of the rank levels available to every
key beneath it, even when consecutive vertices on the heavy path have equal rank. -/
theorem heavy_bill (T : Tree) : T.heavy.bill≤T.size*T.strahler := by
  induction T with
  | nil => simp [heavy,bill,size,lightMass,strahler]
  | node l s dir r ih jh =>
    let d := (node l s dir r).strahler
    have L : l.strahler≤d := left_rank_le ..
    have R : r.strahler≤d := right_rank_le ..
    have D : 0<d := rank_node_pos ..
    change _ ≤ (l.size+1+r.size)*d
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have payL := Nat.mul_le_mul_left l.size L
    have payR := Nat.mul_le_mul_left r.size R
    unfold bill at ih jh
    simp only [heavy_size] at ih jh
    simp only [heavy,bill,size,lightMass,heavy_size]
    by_cases less : l.strahler≤r.strahler
    · simp [less]
      have strict : l.strahler+1≤d := by dsimp [d,strahler]; split <;> omega
      have boost := Nat.mul_le_mul_left l.size strict
      rw [Nat.mul_add,Nat.mul_one] at boost
      omega
    · simp [less]
      have strict : r.strahler+1≤d := by dsimp [d,strahler]; split <;> omega
      have boost := Nat.mul_le_mul_left r.size strict
      rw [Nat.mul_add,Nat.mul_one] at boost
      omega

/-- Unconditional split cost for a binary search tree of arbitrary rank. -/
theorem strahler_cost (T : Tree) (xs : List Int) (n : xs.length=T.size)
    (ord : T.ordered) (fresh : T.Fresh xs) : T.cost xs≤coefficient*(T.size*T.strahler) := by
  have hh : T.heavy.Fresh xs := by simpa [Fresh] using fresh
  have pay := preferred_bound T.heavy xs (by simpa using n) (by simpa) hh
  have upper := Nat.mul_le_mul_left coefficient (heavy_bill T)
  change coefficient*(T.heavy.size+T.heavy.lightMass)≤_ at upper
  rw [heavy_cost] at pay
  omega

end Tree
end DequeSplit
