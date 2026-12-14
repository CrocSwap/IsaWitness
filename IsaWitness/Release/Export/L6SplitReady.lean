/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SplitPage

public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.Release.Export.L6ReadAlignProjection
public import IsaWitness.ModelIface.Step.Export.L6SplitSpe

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.L6.L5A.Split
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
    edscr := ⟨_, IsaWitness.Std.Debug.edscr_answers _, by decide +kernel,
      by decide +kernel, Or.inr (by decide +kernel)⟩
    edeccr := by
      have h := IsaWitness.Std.Debug.edeccr_answers start
      rwa [show BitVec.slice (Register.OSECCR_EL1.get start.regs) 0 32 = 0#32 by decide +kernel] at
        h
    edecr := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel }
  speOff := Leak.Split.spe_disabled
  speIdle := rfl
  brbeOff := IsaWitness.Std.Debug.branchRecordAllowed_el0 _ rfl (by decide +kernel)
    (by unfold haveEL; decide +kernel) (by decide +kernel)

theorem ready : CycleExecReady start := by
  have user : Debug.UserCtx start :=
    ⟨rfl,rfl,by decide +kernel,(fun h => by cases h),by decide +kernel,
      by unfold PmuCountersWellFormed; decide +kernel⟩
  exact ⟨⟨debug_off,user,⟨by decide +kernel,by decide +kernel⟩,fun h => by cases h⟩,
    by decide +kernel, (by unfold haveEL; decide +kernel), by decide +kernel⟩

end IsaWitness.Release.L6.L5A.Split
