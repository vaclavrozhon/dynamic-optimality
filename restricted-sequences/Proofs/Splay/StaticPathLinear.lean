import Splay.PathClass
import Splay.PathReduction
import Splay.RelaxedLinear
import Splay.EncounterProvenance

/-! The fixed-dictionary PATH conjecture for ordinary bottom-up Splay on an
arbitrary initial BST. The specification is imported directly from the
independent public upstream-only target in Splay.PublicPathTarget. -/
namespace SplayPath

theorem ordinary_path_linear : PathBound := by
  apply pathBound_of_peel
  obtain ⟨C,native⟩ := DequeSplay.Relaxed.Trace.bounded_matching_linear 4
  refine ⟨124*C+12,by omega,?_⟩
  intro α inst T bst w peels full
  exact DequeSplay.StaticPath.path_linear_of_relaxed (fun H _=>native H) T bst peels full

theorem ordinary_path_rotations : RotationBound := pathBound_iff_rotationBound.mp ordinary_path_linear

open Lean Elab Command Meta in
run_cmd
  let proof := SplayEncounterAudit.proofClosure (←getEnv) ``ordinary_path_linear
  for n in #[`DequeSplay.StaticPath.actual_path_reduction,
      `DequeSplay.Relaxed.Trace.bounded_matching_linear,
      `DequeSplay.Relaxed.Trace.encounter_raw_small,
      `DequeSplay.Relaxed.Trace.encounter_active_small,
      `DequeSplay.Relaxed.Cohort.physical_all,`DequeSplay.Relaxed.Cohort.young_covered,
      `SplayPath.pathBound_of_peel] do
    unless proof.contains n do throwError "Missing physical PATH dependency {n}"
  for n in #[`DequeSplay.Trace.native_linear, `DequeSplay.ordinary_deque_linear,
      `DequeSplay.ordinary_deque_encounter_direct,`DequeSplay.Trace.encounter_linear] do
    if proof.contains n then throwError "Unexpected unrestricted deque theorem dependency {n}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``ordinary_path_linear,``ordinary_path_rotations] do
    for ax in ←collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {proof.size} local declarations in the ordinary static PATH proof."

#print axioms ordinary_path_linear
#print axioms ordinary_path_rotations
end SplayPath
