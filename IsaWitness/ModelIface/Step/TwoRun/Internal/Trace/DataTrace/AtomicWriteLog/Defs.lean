/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCall.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.UserView IsaWitness.Std.Mem.Store
set_option autoImplicit false

/-- Record the computed operand of each writing atomic, preserving the
ordinary store log for the other calls. -/
def atomicWritesR : WriteFnR
  | _, _, .mem (@Mem.Call.atomic k va cmp op acc), old =>
    if atomicCmpFail acc.modop cmp old then []
    else byteWrites va (Atomic.result acc.modop old cmp op).2 (k / 8)
  | _, r, call, v => plainWritesR r call v

end IsaWitness.Std.Leak
