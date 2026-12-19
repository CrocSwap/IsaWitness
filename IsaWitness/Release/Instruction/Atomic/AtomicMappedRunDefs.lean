/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.MappedState

@[expose] public noncomputable section
open ArmFull
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false

def mappedCas : AccessDescriptor :=
  { storeAcc with
    read := true, atomicop := true, modop := .MemAtomicOp_CAS
    exclusive := false, rcw := false }

end IsaWitness.Release.Instruction.Atomic
