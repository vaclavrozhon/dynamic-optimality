import Audits.CalendarMatrix

/-! The five free chronological groups followed by a strictly southeast
corner. Each column still occurs in exactly one group, so independent
row and column OR contractions preserve avoidance. -/
namespace DequeOscMatrix
open DequeMatrix

structure CornerPattern {α : Type} (row col : α→Nat) extends Pattern row col where
  corner : α
  cornerCol : col guard<col corner
  afterMiddle : row afterCenter<row corner
  afterSides : ∀a∈pairs, row a.2<row corner

namespace CornerPattern
variable {α β : Type} {r c : α→Nat} {r' c' : β→Nat}

def transport (G : CornerPattern r c) (f : α→β)
    (row : ∀a b, r a<r b → r' (f a)<r' (f b))
    (col : ∀a b, c a<c b → c' (f a)<c' (f b)) : CornerPattern r' c' where
  toPattern := G.toPattern.transport f row col
  corner := f G.corner
  cornerCol := col _ _ G.cornerCol
  afterMiddle := row _ _ G.afterMiddle
  afterSides := by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    exact row _ _ (G.afterSides _ hb)

def sites (G : CornerPattern r c) : List α :=
  G.guard :: G.center :: G.afterCenter :: G.pairs.flatMap (fun a=>[a.1,a.2])

theorem sites_range (G : CornerPattern r c) {x : α} (hx : x∈G.sites) :
    r G.guard≤r x ∧ r x<r G.corner ∧ c x≤c G.guard := by
  rcases (show x=G.guard ∨ x=G.center ∨ x=G.afterCenter ∨
      ∃a∈G.pairs,x=a.1 ∨ x=a.2 by simpa [sites,eq_comm] using hx) with h|h|h|⟨a,ha,h⟩
  all_goals have f:=G.first; have cr:=G.centerRows; have ac:=G.afterMiddle
  all_goals have fc:=G.capColumns
  · subst x; omega
  · subst x; omega
  · subst x; omega
  · have sr:=G.sideRows a ha; have sc:=G.sideColumns a ha; have last:=G.afterSides a ha
    rcases h with h|h <;> subst x <;> omega

theorem side_sites (G : CornerPattern r c) {a : α×α} (h : a∈G.pairs) :
    a.1∈G.sites ∧ a.2∈G.sites := by
  constructor
  all_goals simp only [sites,List.mem_cons]; right; right; right; apply List.mem_flatMap.mpr
  · exact ⟨a,h,by simp⟩
  · exact ⟨a,h,by simp⟩

end CornerPattern

def AvoidsCorner (k : Nat) (m : Matrix) (r c : Nat) : Prop :=
  ∀ G : CornerPattern (fun z : Mark m r c => z.row) (fun z => z.col), G.pairs.length≠k

theorem reflects_corner {raw compact : Matrix} {r c r' c' k : Nat}
    (avoid : AvoidsCorner k raw r c) (f : Mark compact r' c'→ Mark raw r c)
    (row : ∀a b, a.row<b.row → (f a).row<(f b).row)
    (col : ∀a b, a.col<b.col → (f a).col<(f b).col) : AvoidsCorner k compact r' c' := by
  intro G hit
  apply avoid (G.transport f row col)
  simpa [CornerPattern.transport,Pattern.transport] using hit

end DequeOscMatrix
