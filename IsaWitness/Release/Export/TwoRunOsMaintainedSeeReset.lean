/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebEnvRebuildFacts
public import IsaWitness.Release.Export.S3RebuildMemFacts
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.TwoRunSeeReset
public import IsaWitness.Cycle.Interface.StateFacts
/-!
# OsMaintainedSeeReset: the OS-maintained premises survive `seeReset` (contract C5)

`seeReset s` sets only the internal `SEE` register. `osMaintained_seeReset`: the OS-maintained
premises at `s` (what an operating system must give at a resume state) hold at
`seeReset s`, the state a cycle starts from, given the EL0 AArch64 user context at `s`
(`bigEndPre`, `Debug.UserCtx`, `NonSecureCycle`). Register facts carry over by definition or by
`agree_seeReset` (`SEE` overlaps none of their locations); the debug answers are re-derived from the
registers (as `SvebEnvRebuild.kept_of_regs`); the walk facts by `cfgAt_seeReset` (memory is
unchanged); alignment and endianness by `noAlignCheck_of_agree` / `littleEndian_of_agree`.
Instances: the closed `SveV1Closed` ones.
-/
open IsaWitness.Release.Export.CycleKeepsUser (agree_seeReset answers_unique kmc_of_agree)
@[expose] public noncomputable section
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.S3RebuildMem
open IsaWitness.Release.Export.SveV1Closed
namespace IsaWitness.Release.Export.OsMaintainedSeeReset
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.S3RebuildCfg
set_option autoImplicit false

section
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- `SEE` overlaps none of the rebuild locations. -/
theorem agree_rebuild_seeReset (s : State) : Agree rebuildLocs s.regs (seeReset s).regs :=
  agree_seeReset (by decide +kernel) s

end

end IsaWitness.Release.Export.OsMaintainedSeeReset
