/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkNoUser
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkPhysicalNoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Step.Shims

/-!
# `MemReadOk.NoUserLeaves`: `NoUser` for non-exception callees of `Mem_read` / `Mem_read__1`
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

#cache_walk_no_user ArmFull.Functions.GranuleProtectionCheck
#cache_walk_no_user ArmFull.Functions.AArch64_GetTranslationStartInfo
#cache_walk_no_user ArmFull.Functions.start_translation
#cache_walk_no_user ArmFull.Functions.end_translation
#cache_walk_no_user ArmFull.Functions.SPEStartCounter
#cache_walk_no_user ArmFull.Functions.SPEStopCounter
#cache_walk_no_user ArmFull.Functions.AArch64_AccessIsTagChecked
#cache_walk_no_user ArmFull.Functions.MemHasTransactionalAccess
#cache_walk_no_user ArmFull.Functions.SPESampleLoadStore
#cache_walk_no_user ArmFull.Functions.AlignmentFault
#cache_walk_no_user ArmFull.Functions.BigEndian
#cache_walk_no_user ArmFull.Functions.AArch64_UnalignedAccessFaults
#cache_walk_no_user ArmFull.Functions.HaveLSE2Ext
#cache_walk_no_user ArmFull.Functions.HaveMTE2Ext
#cache_walk_no_user ArmFull.Functions.HaveTME
#cache_walk_no_user ArmFull.Functions.AllInAlignedQuantity
#cache_walk_no_user ArmFull.Functions.TranslationRegime
#cache_walk_no_user ArmFull.Functions.HaveRME
#cache_walk_no_user ArmFull.Functions.__IMPDEF_boolean
#cache_walk_no_user ArmFull.Functions.ConstrainUnpredictableBool
#cache_walk_no_user ArmFull.Functions.ConstrainUnpredictable
#cache_walk_no_user ArmFull.Functions.AArch64_BreakpointMatch
#cache_walk_no_user ArmFull.Functions.AArch64_WatchpointMatch
#cache_walk_no_user ArmFull.Functions.AArch64_GenerateDebugExceptions
#cache_walk_no_user ArmFull.Functions.HaltOnBreakpointOrWatchpoint
#cache_walk_no_user ArmFull.Functions.IsBreakpointEnabled
#cache_walk_no_user ArmFull.Functions.IsWatchpointEnabled
#cache_walk_no_user ArmFull.Functions.NumBreakpointsImplemented
#cache_walk_no_user ArmFull.Functions.NumWatchpointsImplemented
#cache_walk_no_user ArmFull.Functions.NoFault__1
#cache_walk_no_user ArmFull.Functions.UsingAArch32
#cache_walk_no_user ArmFull.Functions.IsExternalSyncAbort__1
#cache_walk_no_user ArmFull.Functions.IsExternalAbortTakenSynchronously
#cache_walk_no_user ArmFull.Functions.HaveRASExt
#cache_walk_no_user ArmFull.Functions.AArch64_EffectiveTCF

end
