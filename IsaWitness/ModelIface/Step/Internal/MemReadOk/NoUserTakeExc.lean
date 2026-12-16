/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkNoUser
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkPhysicalNoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Step.Shims

/-!
# `MemReadOk.NoUserTakeExc`: `NoUser` for `AArch64_TakeException` / `AArch64_Abort` sub-callees
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk
public section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
set_option Elab.async false

#cache_walk_no_user ArmFull.Functions.AArch64_MaybeZeroRegisterUppers
#cache_walk_no_user ArmFull.Functions.AArch64_ReportException
#cache_walk_no_user ArmFull.Functions.BRBEException
#cache_walk_no_user ArmFull.Functions.GetCurrentEXLOCKEN
#cache_walk_no_user ArmFull.Functions.GetPSRFromPSTATE
#cache_walk_no_user ArmFull.Functions.InsertIESBBeforeException
#cache_walk_no_user ArmFull.Functions.MaybeZeroSVEUppers
#cache_walk_no_user ArmFull.Functions.ResetSVEState
#cache_walk_no_user ArmFull.Functions.SCTLR_read
abbrev notExcTaken (e : ArmFull.exception) : Prop :=
  (match e with | .Error_ExceptionTaken _ => false | _ => true) = true
source_no_user takeUnmasked_notExcTaken :
  fun (b : Bool) => TakeUnmaskedPhysicalSErrorInterrupts b allowing notExcTaken
#cache_walk_no_user ArmFull.Functions.VBAR_read
#cache_walk_no_user ArmFull.Functions.ELR_set__1
#cache_walk_no_user ArmFull.Functions.SPSR_set
#cache_walk_no_user ArmFull.Functions.BranchTo
#cache_walk_no_user ArmFull.Functions.SCTLR_read__1
#cache_walk_no_user ArmFull.Functions.VBAR_read__1
#cache_walk_no_user ArmFull.Functions.AArch64_SyncExternalAbortTarget
#cache_walk_no_user ArmFull.Functions.AArch64_AbortSyndrome
#cache_walk_no_user ArmFull.Functions.AArch64_FaultSyndrome

end
