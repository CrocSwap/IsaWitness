/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all ArmFull
import all IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Single-command projection frame `sysRegFrame_checkNVConds` for `CycleSysReg` (G7 compliant). -/

public section
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

source_success_projection_frame sysRegFrame_checkNVConds :
  (fun (p : Int × Int × Int × Int × Int) => AArch64_CheckNVCondsIfCurrentEL p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) using (fun (s : SequentialState Regs oracleChoiceSource) => (s.mem, s.events, s.cycleCount, s.sailOutput))

end IsaWitness.Std.Leak
end
