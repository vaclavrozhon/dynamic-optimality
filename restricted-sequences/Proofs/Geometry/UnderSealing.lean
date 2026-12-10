import Geometry.UnderArm
import Geometry.ArmSealing

namespace DequeUnder.Arm

theorem sealing (A : DequeUnder.Arm) : DequePhysicalBin.Sealing A.calendar :=
  DequeArm.Arm.sealingFromViews A.calendar
    (fun lx xr pf bl fl bx fx br fr => A.allView lx xr pf bl fl bx fx br fr)

end DequeUnder.Arm
