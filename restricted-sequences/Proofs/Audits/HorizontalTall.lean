import Audits.HorizontalPattern

/-! Every tall chunk provides an increasing column slot for each of
five chosen physical rows. Enough consecutive tall chunks force the full
oscillator using one common early row and one common late row. -/
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix

theorem tall_cap {k n : Nat} {A : Matrix} (ok : AvoidDouble k A (5*n) (5*n))
    (i : Nat) (hi : i<n) (W : List (Fin 5 → Nat))
    (ordered : W.Pairwise (fun a b=>∀h h',a h < b h'))
    (hit : ∀w∈W,∀h,w h<5*n ∧ A (5*i+h.val) (w h)=true) :
    W.length≤2*k+3 := by
  by_cases short : W.length≤2*k+3
  · exact short
  · let atRow (j : Nat) (bound : j<2*k+4) (h : Fin 5) : Mark A (5*n) (5*n) :=
      let pos : j<W.length := by omega
      let old := hit W[j] (List.getElem_mem pos) h
      ⟨5*i+h.val,W[j] h,by have := h.isLt; omega,old.1,old.2⟩
    have advance (u v : Nat) (hu : u<2*k+4) (hv : v<2*k+4) (lt : u<v)
        (a b : Fin 5) : (atRow u hu a).col < (atRow v hv b).col := by
      exact (List.pairwise_iff_getElem.mp ordered) u v (by omega) (by omega) lt a b
    let frame : Frame k A (5*n) (5*n) := {
      guard := atRow (2*k+3) (by omega) 0
      center := atRow (2*k) (by omega) 2
      later := 5*i+3
      laterBound := by omega
      early := by simp [atRow]
      middle := by simp [atRow]
      p := fun h=>atRow (2*h.val) (by have := h.isLt; omega) 1
      q := fun h=>atRow (2*h.val+1) (by have := h.isLt; omega) 4
      leftRows := by intro h; simp [atRow]
      rightRows := by intro h; change 5*i+3<5*i+4; omega
      arms := by
        intro h
        have hi := h.isLt
        constructor <;> apply advance <;> omega
      order := by
        intro h j lt
        have hh : h.val<j.val := lt
        have lh := h.isLt
        have lj := j.isLt
        apply advance <;> omega
    }
    let g := atRow (2*k+1) (by omega) 3
    let h := atRow (2*k+2) (by omega) 3
    exfalso
    exact double_iff.mp ok frame g.col h.col
      (advance (2*k) (2*k+1) (by omega) (by omega) (by omega) 2 3)
      (advance (2*k+1) (2*k+2) (by omega) (by omega) (by omega) 3 3)
      (advance (2*k+2) (2*k+3) (by omega) (by omega) (by omega) 3 0) g.hit h.hit

end DequeHorizontal
