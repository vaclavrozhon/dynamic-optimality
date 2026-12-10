import Splay.PublicLinearTarget
import Splay.LinearDeque
import Lean.Util.CollectAxioms

/-! Standalone client of the ordinary deque theorem. The statement is
constructed in PublicLinearTarget without any local implementation import.
This check rejects both a mismatch of types and any axiom outside the
public challenge's three-element whitelist. -/
namespace TarjanDeque

theorem checked_rotation_bound : RotationBound := DequeSplay.ordinary_deque_linear
theorem checked_input_bound : InputBound := target_iff.mp checked_rotation_bound

open Lean Elab Command Meta in
run_cmd
  let main ← getConstInfo ``DequeSplay.ordinary_deque_linear
  liftTermElabM do
    unless ← isDefEq main.type (mkConst ``RotationBound) do
      throwError "The exported theorem has a different type from the independent deque target"
  let permitted := #[``propext, ``Quot.sound, ``Classical.choice]
  for ax in ← collectAxioms ``checked_input_bound do
    unless permitted.contains ax do
      throwError "The public deque proof uses an unpermitted axiom: {ax}"

#print axioms DequeSplay.ordinary_deque_linear
#print axioms TarjanDeque.checked_input_bound

end TarjanDeque
