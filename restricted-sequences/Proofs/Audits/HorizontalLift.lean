import Audits.HorizontalPattern

/-! Lifting witnesses with one or two central horizontal entries out of
the five-by-five tiles in the tuple-oscillator recurrence. -/
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix

abbrev TileSingles (A C : Matrix) (n : Nat) :=
  ∀i<n,∀j<n,C i j=true→∃u<5,∃a<5,A (5*i+u) (5*j+a)=true

private theorem lift_tile {A C : Matrix} {n : Nat} (hs : TileSingles A C n)
    (m : Mark C n n) :
    ∃p : Mark A (5*n) (5*n), 5*m.row≤p.row ∧ p.row<5*m.row+5 ∧
      5*m.col≤p.col ∧ p.col<5*m.col+5 := by
  obtain ⟨u,hu,a,ha,hit⟩ := hs _ m.rowBound _ m.colBound m.hit
  have r := m.rowBound
  have c := m.colBound
  exact ⟨⟨5*m.row+u,5*m.col+a,by omega,by omega,hit⟩,by simp <;> omega,by simp <;> omega,
    by simp <;> omega,by simp <;> omega⟩

private theorem lift_frame {A C : Matrix} {k n : Nat} (hs : TileSingles A C n)
    (G : Frame k C n n) {u : Nat} (hu : u<5) :
    ∃F : Frame k A (5*n) (5*n),
      F.later=5*G.later+u ∧ F.center.col<5*G.center.col+5 ∧ 5*G.guard.col≤F.guard.col := by
  classical
  let take (z : Mark C n n) := Classical.choose (lift_tile hs z)
  have atPos (z : Mark C n n) : 5*z.row≤(take z).row ∧ (take z).row<5*z.row+5 ∧
      5*z.col≤(take z).col ∧ (take z).col<5*z.col+5 := Classical.choose_spec (lift_tile hs z)
  have r := G.laterBound
  let F := G.map take (5*G.later+u) (by omega)
    (by intro a b h; have := atPos a; have := atPos b; omega)
    (by intro a b h; have := atPos a; have := atPos b; omega)
    (by intro a h; have := atPos a; omega)
    (by intro a h; have := atPos a; omega)
  exact ⟨F,rfl,(atPos G.center).2.2.2,(atPos G.guard).2.2.1⟩

theorem dense_avoids {A D : Matrix} {n k : Nat} (ok : AvoidDouble k A (5*n) (5*n))
    (dense : ∀i<n,∀j<n,D i j=true→∃u<5,∃a<5,∃b<5,a<b ∧
      A (5*i+u) (5*j+a)=true ∧ A (5*i+u) (5*j+b)=true) :
    DequeOscMatrix.Avoids k D n n := by
  have single : TileSingles A D n := by
    intro i hi j hj d
    obtain ⟨u,hu,a,ha,_,_,_,x,_⟩ := dense _ hi _ hj d
    exact ⟨u,hu,a,ha,x⟩
  intro G len
  let g := G.afterCenter
  obtain ⟨u,hu,a,ha,b,hb,ab,one,two⟩ := dense _ g.rowBound _ g.colBound g.hit
  let C := fromPattern G len
  obtain ⟨F,row,center,guard⟩ := lift_frame single C hu
  have lower : C.center.col<g.col := G.capColumns.1
  have upper : g.col<C.guard.col := G.capColumns.2
  change F.later=5*g.row+u at row
  apply double_iff.mp ok F (5*g.col+a) (5*g.col+b) (by omega) (by omega) (by omega)
  · rwa [row]
  · rwa [row]

theorem starts_avoid {A Q : Matrix} {n k : Nat} (ok : AvoidDouble k A (5*n) (5*n))
    (single : TileSingles A Q n)
    (pair : ∀i<n,∀j<n,∀l<n,j<l→Q i j=true→Q i l=true→
      ∃u<5,∃x y,5*j≤x ∧ x<y ∧ y<5*l+5 ∧ A (5*i+u) x=true ∧ A (5*i+u) y=true) :
    AvoidDouble k Q n n := by
  rw [double_iff]
  intro G j l low jl high hj hl
  obtain ⟨u,hu,x,y,lx,xy,yu,one,two⟩ := pair _ G.laterBound j (by have := G.guard.colBound; omega)
    l (by have := G.guard.colBound; omega) jl hj hl
  obtain ⟨F,row,center,guard⟩ := lift_frame single G hu
  apply double_iff.mp ok F x y (by omega) xy (by omega)
  · rwa [row]
  · rwa [row]

end DequeHorizontal
