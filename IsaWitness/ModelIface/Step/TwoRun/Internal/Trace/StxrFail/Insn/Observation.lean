/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak.StxrFail
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Registers, memory, tags and events. -/
def rmteObs (s : State) :=
  (s.regs, s.mem, s.tags, s.events)

end IsaWitness.Std.Leak.StxrFail
