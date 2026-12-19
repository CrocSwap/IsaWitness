/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.AluWord
public import IsaWitness.Release.Export.UserSplitReady
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Release.TwoRun.AluWord IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.Release.Instruction.Lanes.Split
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
theorem mappedAlu : AluBase start ∧ Register.SEE.get start.regs = -1 := by
  refine ⟨⟨ready.1.user, debug_off, ?_, ?_, ?_⟩, ?_⟩
  · decide +kernel
  · unfold ImplementationParametersWellFormed ValidImplementedVectorLength
    decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals simp only [DebugResourcesWellFormed, DebugCountOk, PmuCountersWellFormed,
      PAMaxWellFormed, ZeroBlockWellFormed, BrbeRecordsWellFormed, RmeDependencies,
      Res0WalkWellFormed, MairEncodingsWellFormed, MairByteOk,
      GptConfigWellFormed, RealmEL2] <;> decide +kernel
  · decide +kernel
end IsaWitness.Release.Export.InstructionFacts.TwoRun
