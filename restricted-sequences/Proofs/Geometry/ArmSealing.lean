import Geometry.NormalizedArm
import Audits.PhysicalBin

/-! Physical bin sealing on the same concrete receiving arm as the oscillator.
The two certified uses of the interval have identical real timestamps and share
the intermediate true scans, including any blocked push/idle rows. -/
namespace DequeArm.Arm
open DequeSwitch DequeOscillator DequePhysicalBin

private def timeRows (row : Nat → Row) (start : Nat) : Nat → List Row
  | 0 => []
  | n+1 => row start :: timeRows row (start+1) n

private theorem replayThrough {state : Nat → Window} {row : Nat → Row} (start n : Nat)
    (step' : ∀ t, start≤t → t<start+n+1 → step (state t) (row t)=state (t+1))
    (fresh : ∀ t, start≤t → t<start+n+1 → Fresh (state t) (row t))
    (hit : pivotHit (state (start+n)) (row (start+n))) :
    Legal (state start) (timeRows row start (n+1)) ∧
      During pivotHit (state start) (timeRows row start (n+1)) := by
  induction n generalizing start with
  | zero =>
    have hf := fresh start (by omega) (by omega)
    simpa [timeRows,Legal,During,hf] using hit
  | succ n ih =>
    have rest := ih (start+1) (fun t lo hi=>step' t (by omega) (by omega))
      (fun t lo hi=>fresh t (by omega) (by omega)) (by simpa [Nat.add_assoc,Nat.add_comm 1] using hit)
    have head := step' start (by omega) (by omega)
    change (Fresh (state start) (row start) ∧ Legal _ _) ∧
      (pivotHit (state start) (row start) ∨ During _ _ _)
    rw [head]
    exact ⟨⟨fresh _ (by omega) (by omega),rest.1⟩,Or.inr rest.2⟩

private theorem replayLegal {state : Nat → Window} {row : Nat → Row} (start n : Nat)
    (step' : ∀ t, start≤t → t<start+n → step (state t) (row t)=state (t+1))
    (fresh : ∀ t, start≤t → t<start+n → Fresh (state t) (row t)) :
    Legal (state start) (timeRows row start n) := by
  induction n generalizing start with
  | zero => trivial
  | succ n ih =>
    change Fresh (state start) (row start) ∧ Legal _ _
    rw [step' start (by omega) (by omega)]
    exact ⟨fresh _ (by omega) (by omega),ih (start+1)
      (fun t lo hi=>step' t (by omega) (by omega)) (fun t lo hi=>fresh t (by omega) (by omega))⟩

theorem sealingFromViews (cal : DequeOscillator.Calendar)
    (views : ∀ {l x r p f}, cal.death l<cal.death x → cal.death x<cal.death r → p≤f →
      cal.birth l<p → f<cal.death l → cal.birth x<p → f<cal.death x →
      cal.birth r<p → f<cal.death r → DequeOscillator.View cal.far l x r p f cal.touch) :
    DequePhysicalBin.Sealing cal := by
  intro l x r a b lx xr ab bl fl bx fx br fr
  let v := views lx xr (Nat.le_of_lt ab) bl fl bx fx br fr
  let start := a+1
  let n := b-start
  have eq : start+n=b := by dsimp [n,start]; omega
  have s (t : Nat) (l : start≤t) (h : t<start+n+1) :=
    v.nextState t (by dsimp [start] at l; omega) (by omega)
  have f (t : Nat) (l : start≤t) (h : t<start+n+1) :=
    v.fresh t (by dsimp [start] at l; omega) (by omega)
  have first := v.nextState a (by omega) (by omega)
  refine ⟨⟨v.state a,v.row a,timeRows v.row start (n+1),v.fresh a (by omega) (by omega),
    ?_,v.leftMark a (by omega) (by omega),v.rightMark a (by omega) (by omega),?_⟩⟩
  · rw [first]
    exact replayLegal start (n+1) (fun t lo hi=>s t lo (by omega)) (fun t lo hi=>f t lo (by omega))
  · intro hit
    have last := v.pivotMark b (by omega) (by omega) hit
    rw [first]
    exact (replayThrough start n s f (by rw [eq]; exact last)).2

theorem sealing (A : DequeArm.Arm) : DequePhysicalBin.Sealing A.calendar :=
  sealingFromViews A.calendar (fun lx xr pf bl fl bx fx br fr => A.allView lx xr pf bl fl bx fx br fr)

end DequeArm.Arm
