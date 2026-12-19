/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore.Defs

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false

def loadAcc : AccessDescriptor :=
  { storeAcc with read := true, write := false, exclusive := false, atomicop := false,
                  rcw := false }

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
