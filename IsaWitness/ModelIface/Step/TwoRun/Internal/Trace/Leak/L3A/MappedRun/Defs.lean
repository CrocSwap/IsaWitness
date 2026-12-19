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

def result := translate config (memOf start) (accessOf storeAcc true) 0#64

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
