/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedQuantities

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedQuantities
set_option autoImplicit false

theorem quantity_of_byte :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (va : BitVec (64 : Nat)),
      IsaWitness.Std.Mem.Store.inQuantity16 va (1 : Nat) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.quantity_of_byte

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedQuantities
