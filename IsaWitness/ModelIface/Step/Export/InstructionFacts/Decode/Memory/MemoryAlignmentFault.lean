/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryAlignmentFaultDefs
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryAlignmentFault

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryAlignmentFault
set_option autoImplicit false

theorem inQuantity16Flag_iff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (va : BitVec (64 : Nat)) (n : Nat),
      Iff (Eq.{1} (IsaWitness.Std.Translate.Proof.inQuantity16Flag va n) Bool.true)
        (IsaWitness.Std.Mem.Store.inQuantity16 va n) :=
  @_root_.IsaWitness.Std.Translate.Proof.inQuantity16Flag_iff

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryAlignmentFault
