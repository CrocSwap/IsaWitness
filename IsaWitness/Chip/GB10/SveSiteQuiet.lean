/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.CycleEventsSat
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace SveSiteExample
private noncomputable def valid (w : BitVec 32) := CycleEventsSat.pendCheck (image w)

private theorem quiet0 : valid 0x0420e3e6#32 = true := by decide +kernel

private theorem quiet1 : valid 0x25221fe0 = true := by decide +kernel

private theorem quiet2 : valid 0x25221cc1 = true := by decide +kernel

private theorem quiet3 : valid 0xa400a020 = true := by decide +kernel

private theorem quiet4 : valid 0xa401a421 = true := by decide +kernel

private theorem quiet5 : valid 0xe400e000 = true := by decide +kernel

private theorem quiet6 : valid 0xe401e401 = true := by decide +kernel

end SveSiteExample
end IsaWitness.Chip.GB10
