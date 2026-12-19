/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSplitImage
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
namespace Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
theorem first : InScope initial 0xff8#64 simd (cfg 0xff8#64) :=
  scope _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Base
end IsaWitness.Release.Instruction.Lanes.Split
