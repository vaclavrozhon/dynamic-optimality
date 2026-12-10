import Audits.Epochs
import Geometry.LookProgram

/-! Uniformize a local six-action estimate by cutting the actual input
word at quarter-size epochs, with one-step epochs on small deques. -/

namespace DequeLooks
open DequeHeights

private theorem size_step (xs : List Int) (r : Int × Action) :
    (step r.1 r.2 xs).length≤xs.length+1 := by
  obtain ⟨t,a⟩ := r
  cases a <;> simp [step,DequeEpoch.scan_length] <;> omega

private theorem size_run (xs : List Int) (p : Program) : (Run xs p).length≤xs.length+p.length := by
  induction p generalizing xs with
  | nil => simp [Run]
  | cons r p ih =>
    have rose := size_step xs r
    obtain ⟨t,a⟩ := r
    change (step t a xs).length≤xs.length+1 at rose
    have next := ih (step t a xs)
    simp only [Run,List.length_cons]; omega

private theorem tiny (xs : List Int) (t : Int) (a : Action) (small : xs.length<8) :
    price t a xs≤8 := by
  cases a with
  | pushL | pushR => exact Nat.le_of_lt (by decide : 1<8)
  | popL | lookL => exact Nat.le_trans (List.count_le_length ..) (by rw [DequeEpoch.scan_length]; omega)
  | popR | lookR => exact Nat.le_trans (List.count_le_length ..) (by rw [DequeEpoch.scan_length,List.length_reverse]; omega)

private theorem split (xs : List Int) (p q : Program) (ok : Valid xs (p++q)) :
    Valid xs p ∧ Valid (Run xs p) q ∧ Cost xs (p++q)=Cost xs p+Cost (Run xs p) q := by
  induction p generalizing xs with
  | nil => exact ⟨trivial,ok,by simp [Cost,Run]⟩
  | cons r p ih =>
    obtain ⟨t,a⟩ := r
    have rest := ih (step t a xs) ok.2.2
    exact ⟨⟨ok.1,ok.2.1,rest.1⟩,rest.2.1,by simp [Cost,Run,rest.2.2,Nat.add_assoc]⟩

/-- The constants are intentionally common to insertion, deletion and
both nondeleting endpoint searches. -/
theorem arbitrary_cost {D : Nat} (localBound : LocalBound D) (xs : List Int) (p : Program)
    (ok : Valid xs p) : Cost xs p≤D*xs.length+(9*D+8)*p.length := by
  generalize measure : p.length=m
  induction m using Nat.strongRecOn generalizing xs p with
  | ind m ih =>
    rw [←measure]
    by_cases large : 8≤xs.length
    · by_cases finalEpoch : p.length≤xs.length/4
      · have := localBound xs p ok large finalEpoch
        omega
      · let q := xs.length/4
        let first := p.take q
        let rest := p.drop q
        let y := Run xs first
        have joins : first++rest=p := List.take_append_drop _ _
        have full : first.length=q := by simp [first,Nat.min_eq_left (by dsimp [q]; omega : q≤p.length)]
        have remaining : rest.length=p.length-q := by simp [rest]
        have quota : 0<q ∧ xs.length≤8*q := by dsimp [q]; omega
        have pieces := split xs first rest (joins ▸ ok)
        have fee := localBound xs first pieces.1 large (by rw [full]; exact Nat.le_refl _)
        have tail := ih rest.length (by omega) y rest pieces.2.1 rfl
        have grow : y.length≤xs.length+q := by simpa [y,full] using size_run xs first
        have pay := Nat.mul_le_mul_left D quota.2
        have allowance := Nat.mul_le_mul_left D grow
        rw [Nat.mul_add] at allowance
        have charge : D*(8*q)=8*(D*q) := by ac_rfl
        rw [charge] at pay
        have total := pieces.2.2
        rw [joins] at total
        change Cost xs p=Cost xs first+Cost y rest at total
        have len : rest.length+q=p.length := by omega
        have sum : (9*D+8)*rest.length+(9*D+8)*q=(9*D+8)*p.length := by rw [←Nat.mul_add,len]
        have extra : (9*D+8)*q=9*(D*q)+8*q := by rw [Nat.add_mul,Nat.mul_assoc]
        omega
    · cases p with
      | nil => simp [Cost]
      | cons r rest =>
        have grow := Nat.mul_le_mul_left D (size_step xs r)
        rw [Nat.mul_succ] at grow
        obtain ⟨t,a⟩ := r
        have fee := tiny xs t a (by omega)
        have tail := ih rest.length (by simp at measure; omega) (step t a xs) rest ok.2.2 rfl
        change D*(step t a xs).length≤D*xs.length+D at grow
        simp only [Cost,List.length_cons,Nat.mul_succ]
        omega

end DequeLooks
