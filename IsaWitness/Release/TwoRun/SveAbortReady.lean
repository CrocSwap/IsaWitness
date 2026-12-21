/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config
public import IsaWitness.ModelIface.Step.Export.TwoRunMappedAbort
import IsaWitness.ModelIface.Arch.Export.BranchProfOff
import IsaWitness.ModelIface.Step.Export.TwoRunProfileOff
import IsaWitness.Release.Export.UserSplitFrame
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Step.Interface.Ready

public noncomputable section
open IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte
namespace IsaWitness.Release.SveEntryReadiness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Std.Exception
open IsaWitness.Std.UserView IsaWitness.Release.Instruction.Lanes
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false

theorem ready : CycleExecReady u := by
  have user : Debug.UserCtx u :=
    ⟨rfl, rfl, by decide +kernel, (fun h => by cases h), by decide +kernel,
      by unfold PmuCountersWellFormed; decide +kernel⟩
  have off : Debug.Off u := by
    refine ⟨⟨rfl, rfl⟩, ?_, ?_, rfl, ?_⟩
    · refine ⟨⟨_, IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config.edscr_answers u, by decide +kernel,
        by decide +kernel, Or.inr (by decide +kernel)⟩, ?_, ?_⟩
      · have h := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config.edeccr_answers u
        rwa [show BitVec.slice (Register.OSECCR_EL1.get u.regs) 0 32 = 0#32 by decide +kernel] at h
      · exact Split.debug_off.noHalt.edecr
    · haveI := stepSupplier
      apply IsaWitness.ModelIface.Step.TwoRun.ProfileOff.speOffR_of_answers
        Split.debug_off.speOff
      intro l h
      refine Eq.trans (b := l.copy u.regs u.regs) ?_ (LocAlg.copy_self _ _)
      simp [SpeQuery.speReads, regimeReads] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst l <;> rfl
    · exact IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config.branchRecordAllowed_el0 _ rfl (by decide +kernel)
        (by unfold Regime.haveEL; decide +kernel) (by decide +kernel)
  exact ⟨⟨off, user, ⟨by decide +kernel, by decide +kernel⟩, fun h => by cases h⟩,
    by decide +kernel, (by unfold Regime.haveEL; decide +kernel), by decide +kernel⟩

end IsaWitness.Release.SveEntryReadiness
end
