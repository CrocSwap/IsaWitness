/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all ArmFull
import all IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Single-command projection frame `sysRegFrame_pmuMask` for `CycleSysReg` (G7 compliant). -/

public section
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

source_success_projection_frame sysRegFrame_pmuMask :
  (fun (_ : Unit) => PMUCounterMask ()) using (fun (s : SequentialState Regs oracleChoiceSource) => (s.mem, s.events, s.cycleCount, s.sailOutput, s.regs.PSTATE.EL, s.regs.gpr))

end IsaWitness.Std.Leak
end
