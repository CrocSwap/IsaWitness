/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.PCKeepGen

@[expose] public noncomputable section
/-!
# D2771: `PCKeep` of the steps of a cycle before `__FetchInstr`

On the path of `__TopLevel` that fetches (`TakePendingInterrupts` returned `false`), the steps
before `__FetchInstr (ThisInstrAddr 64)` are: `Halted`, `TakePendingInterrupts`,
`CheckResetCatch` (when the last branch was a reset), the `EDSCR` pipe-advance write, and the
`CheckPending*Catch` steps (when `EDESR` is non-zero). Each keeps `_PC` on a normal return. The only
`_PC` writer they reach is `BranchTo` (from `AArch64_TakeException` and the TME abort
`FailTransaction__1`), and there it is always followed by `EndOfInstruction`, which throws.
-/

#pk_direct_range ArmFull.Functions.TakePendingInterrupts 0 900
#pk_direct_fn ArmFull.Functions.TakePendingInterrupts
#pk_direct_range ArmFull.Functions.CheckPendingExceptionCatch 0 400
#pk_direct_fn ArmFull.Functions.CheckPendingExceptionCatch
#pk_direct_fn ArmFull.Functions.CheckPendingOSUnlockCatch
#pk_direct_fn ArmFull.Functions.CheckPendingResetCatch
#pk_direct_range ArmFull.Functions.CheckResetCatch 0 400
#pk_direct_fn ArmFull.Functions.HaveDoPD
#pk_direct_fn ArmFull.Functions.CheckResetCatch
#pk_direct_fn ArmFull.Functions.Halted
#pk_direct_fn ArmFull.Functions.EDSCR_read
#pk_direct_fn ArmFull.Functions.EDSCR_write
#pk_direct_fn ArmFull.Functions.ThisInstrAddr
