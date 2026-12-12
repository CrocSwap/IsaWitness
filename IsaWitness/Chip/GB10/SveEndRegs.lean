/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Chip.GB10.SveRetiredRegs
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Cycle.Internal.CycleProfilingLevel
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleBttCuts
import all IsaWitness.Std.Arch.Translate.Internal.Run

import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleLatchedNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.CycleExecuteFrames

/-- The epilogue preserves all three banks, including on exception paths. -/
theorem sve_end_regs {u final : State} (endReady : CycleEpilogueReady u)
    (done : userEnd u = .ok () final) :
    final.regs.gpr = u.regs.gpr ∧ final.regs._P = u.regs._P ∧ final.regs._Z = u.regs._Z := by
  have idle := ((cycleEpilogueReady_iff u).1 endReady).1
  obtain ⟨a,y,core,frame⟩ := userEndCore_run u
  cases a
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool) y = .ok y.regs.ShouldAdvanceSS y := rfl
  rw [userEnd_eq_core] at done
  simp only [bind,EStateM.bind,Debug.Off.spePost_idle_run u idle,core,read] at done
  have last : observedRegs final = observedRegs y := by
    split at done
    · have h := advanceSoftwareStepRegs y
      rw [done] at h
      exact h
    · cases done
      rfl
  have all := last.trans frame
  simpa only [observedRegs,Prod.mk.injEq] using all

end IsaWitness.Chip.GB10
end
