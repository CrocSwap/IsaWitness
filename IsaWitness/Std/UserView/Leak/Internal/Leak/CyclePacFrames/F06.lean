/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all ArmFull
import all IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Single-command projection frame `pacFrame_s1reg1` for `CyclePacCalls` (G7 compliant). -/

public section
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

source_success_projection_frame pacFrame_s1reg1 :
  (fun (_ : Unit) => S1TranslationRegime__1 ()) using (fun (s : SequentialState Regs oracleChoiceSource) => (s.mem, s.events, s.cycleCount, s.sailOutput))

end IsaWitness.Std.Leak
end
