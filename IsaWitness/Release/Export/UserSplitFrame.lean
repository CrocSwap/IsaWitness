/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSplitReady

public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.ModelIface.Step.Export.UserSplitSpe

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime

theorem frame : ExecFrame start.regs := by
  have params : ImplementationParametersWellFormed start.regs :=
    ⟨by unfold ValidImplementedVectorLength; decide +kernel, fun h => by cases h⟩
  have live : Exception.EntryLivenessConfig start.regs :=
    ⟨by decide +kernel, by decide +kernel, by unfold noAArch32Above; decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, params⟩
  exact ⟨⟨live,by decide +kernel,by decide +kernel⟩,rfl⟩

end IsaWitness.Release.Instruction.Lanes.Split
