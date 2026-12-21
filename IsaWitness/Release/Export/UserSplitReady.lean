/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config
public import IsaWitness.Release.Export.UserSplitPage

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

variable [IsaWitness.ModelIface.ModelFacts.ForArch]

theorem debug_off : Debug.Off start where
  mdscr := ⟨rfl,rfl⟩
  noHalt := {
    edscr := ⟨_, IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config.edscr_answers _, by decide +kernel,
      by decide +kernel, Or.inr (by decide +kernel)⟩
    edeccr := by
      have h := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config.edeccr_answers start
      rwa [show BitVec.slice (Register.OSECCR_EL1.get start.regs) 0 32 = 0#32 by decide +kernel] at
        h
    edecr := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel }
  speOff := Leak.Split.spe_disabled
  speIdle := rfl
  brbeOff := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config.branchRecordAllowed_el0 _ rfl (by decide +kernel)
    (by unfold haveEL; decide +kernel) (by decide +kernel)

theorem ready : CycleExecReady start := by
  have user : Debug.UserCtx start :=
    ⟨rfl,rfl,by decide +kernel,(fun h => by cases h),by decide +kernel,
      by unfold PmuCountersWellFormed; decide +kernel⟩
  exact ⟨⟨debug_off,user,⟨by decide +kernel,by decide +kernel⟩,fun h => by cases h⟩,
    by decide +kernel, (by unfold haveEL; decide +kernel), by decide +kernel⟩

end IsaWitness.Release.Instruction.Lanes.Split
