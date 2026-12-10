import Audits.OscillatorFinite

/-! Five separated row groups of the relaxed oscillator, with an entire
ordered tuple required on one physical row in its fourth group. -/
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix

structure Frame (k : Nat) (m : Matrix) (r c : Nat) where
  guard : Mark m r c
  center : Mark m r c
  later : Nat
  laterBound : later<r
  early : guard.row<center.row
  middle : center.row<later
  p : Fin k → Mark m r c
  q : Fin k → Mark m r c
  leftRows : ∀i,guard.row<(p i).row ∧ (p i).row<center.row
  rightRows : ∀i,later<(q i).row
  arms : ∀i,(p i).col<(q i).col ∧ (q i).col<center.col
  order : ∀i j,i<j → (q i).col<(p j).col

def AvoidMany (k b : Nat) (m : Matrix) (r c : Nat) : Prop :=
  ∀G : Frame k m r c, ∀js : List Nat, js.Pairwise (·<·) →
    (∀j∈js,G.center.col<j ∧ j<G.guard.col ∧ m G.later j=true) → js.length<b

abbrev AvoidDouble (k : Nat) := AvoidMany k 2

theorem double_iff {k r c : Nat} {m : Matrix} :
    AvoidDouble k m r c ↔ ∀G : Frame k m r c, ∀x y,
      G.center.col<x → x<y → y<G.guard.col → m G.later x=true → m G.later y=true → False := by
  constructor
  · intro ok G x y a b d hx hy
    have e := ok G [x,y] (by simp [b]) (by
      intro j h; simp at h
      rcases h with rfl|rfl
      · exact ⟨a,by omega,hx⟩
      · exact ⟨by omega,d,hy⟩)
    simp at e
  · intro no G js ord hit
    cases js with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have hx := hit x List.mem_cons_self
        have hy := hit y (List.mem_cons_of_mem _ List.mem_cons_self)
        have lt := (List.pairwise_cons.mp ord).1 y List.mem_cons_self
        exact False.elim (no G x y hx.1 lt hy.2.1 hx.2.2 hy.2.2)

def Frame.map {k r c r' c' : Nat} {m m' : Matrix} (G : Frame k m r c)
    (f : Mark m r c → Mark m' r' c') (h : Nat) (hb : h<r')
    (rows : ∀a b,a.row<b.row → (f a).row<(f b).row)
    (cols : ∀a b,a.col<b.col → (f a).col<(f b).col)
    (below : ∀a,a.row<G.later → (f a).row<h)
    (above : ∀a,G.later<a.row → h<(f a).row) : Frame k m' r' c' where
  guard := f G.guard
  center := f G.center
  later := h
  laterBound := hb
  early := rows _ _ G.early
  middle := below _ G.middle
  p i := f (G.p i)
  q i := f (G.q i)
  leftRows i := ⟨rows _ _ (G.leftRows i).1,rows _ _ (G.leftRows i).2⟩
  rightRows i := above _ (G.rightRows i)
  arms i := ⟨cols _ _ (G.arms i).1,cols _ _ (G.arms i).2⟩
  order i j lt := cols _ _ (G.order i j lt)

def fromPattern {k r c : Nat} {m : Matrix}
    (G : Pattern (fun z : Mark m r c=>z.row) (fun z=>z.col))
    (size : G.pairs.length=k) : Frame k m r c where
  guard := G.guard
  center := G.center
  later := G.afterCenter.row
  laterBound := G.afterCenter.rowBound
  early := G.first
  middle := G.centerRows
  p i := (G.pairs[i.val]'(by omega)).1
  q i := (G.pairs[i.val]'(by omega)).2
  leftRows i := by
    have h := G.sideRows _ (List.getElem_mem (l:=G.pairs) (n:=i.val) (by omega))
    exact ⟨h.1,h.2.1⟩
  rightRows i := (G.sideRows _ (List.getElem_mem (l:=G.pairs) (n:=i.val) (by omega))).2.2
  arms i := G.sideColumns _ (List.getElem_mem (l:=G.pairs) (n:=i.val) (by omega))
  order i j lt := G.separated.rel_getElem_of_lt (show i.val<G.pairs.length by omega) (show j.val<G.pairs.length by omega) lt

end DequeHorizontal
