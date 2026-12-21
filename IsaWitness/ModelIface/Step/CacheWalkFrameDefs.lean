/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.UserView.Decode.CacheWalk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- The only registers that the full translation walk can change, including on model errors. -/
def walkWrites : Footprint :=
  [.bBitVec_32 .GICC_CTLR, .bBool .InGuardedPage, .bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS,
   .bInt .__num_ctx_breakpoints, .bOption_InterruptID .__GIC_Active, .bOption_InterruptID
       .__GIC_Pending]

def walkSnapshot (s : State) : Regs := Footprint.restore walkWrites default s.regs

end IsaWitness.Std.UserView.Decode.CacheWalk
