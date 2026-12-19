/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSplitFirst
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
namespace Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
theorem second : InScope initial 0x1000#64 simd (cfg 0x1000#64) :=
  scope _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Base
end IsaWitness.Release.Instruction.Lanes.Split
