/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedPairDefs
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
open IsaWitness.Std IsaWitness.ModelIface.Arch.S3Fetch

/-- Sixteen backed bytes and the instruction prefix's pipeline advance. -/
def piped : State := { start16 with regs := pipeReg.set () start16.regs }

end IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
