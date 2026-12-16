/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.TakeExcMain
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.MemReadErrLeaves`: `NoUser` and `errCoreProj` frames for abort/debug leaves
-/

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk
public section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option Elab.async false

#cache_walk_no_user ArmFull.Functions.AArch64_RouteToSErrorOffset
#cache_walk_no_user ArmFull.Functions.IsExternalAbort__1
#cache_walk_no_user ArmFull.Functions.IsSecondStage
#cache_walk_no_user ArmFull.Functions.ReportAsGPCException
#cache_walk_no_user ArmFull.Functions.IsDebugException
#cache_walk_no_user ArmFull.Functions.AArch64_ReportTagCheckFault
#cache_walk_no_user ArmFull.Functions.HaveMTEAsymFaultExt
#cache_walk_no_user ArmFull.Functions.HaveMTEAsyncExt
#cache_walk_no_user ArmFull.Functions.HaveAccessFlagUpdateExt
#cache_walk_no_user ArmFull.Functions.HaveAtomicExt
#cache_walk_no_user ArmFull.Functions.HaveDirtyBitModifierExt
#cache_walk_no_user ArmFull.Functions.PhysMemRead
#cache_walk_no_user ArmFull.Functions.PhysMemTagRead
#cache_walk_no_user ArmFull.Functions.IPAValid

namespace IsaWitness.Std.Mem.MemReadOk

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.MemReadOk.occLabel_errCore"

source_success_projection_frame abortSyndrome_ec :
  fun (ec : Exception) (f : FaultRecord) (va : BitVec 64) (el : BitVec 2) =>
    AArch64_AbortSyndrome ec f va el using errCoreProj
source_success_projection_frame routeSError_ec :
  fun (el : BitVec 2) => AArch64_RouteToSErrorOffset el using errCoreProj
source_success_projection_frame syncExtTarget_ec :
  fun (f : FaultRecord) => AArch64_SyncExternalAbortTarget f using errCoreProj
source_success_projection_frame isExtAbort1_ec :
  fun (f : FaultRecord) => IsExternalAbort__1 f using errCoreProj
source_success_projection_frame isSecondStage_ec :
  fun (f : FaultRecord) => IsSecondStage f using errCoreProj
source_success_projection_frame reportGPC_ec :
  fun (f : FaultRecord) => ReportAsGPCException f using errCoreProj
source_success_projection_frame isDebugExc_ec :
  fun (f : FaultRecord) => IsDebugException f using errCoreProj
source_success_projection_frame reportTCF_ec :
  fun (el : BitVec 2) (el0 : BitVec 1) => AArch64_ReportTagCheckFault el el0 using errCoreProj
source_success_projection_frame haveMTEAsym_ec :
  fun (u : Unit) => HaveMTEAsymFaultExt u using errCoreProj
source_success_projection_frame haveMTEAsync_ec :
  fun (u : Unit) => HaveMTEAsyncExt u using errCoreProj
source_success_projection_frame haveAFU_ec :
  fun (u : Unit) => HaveAccessFlagUpdateExt u using errCoreProj
source_success_projection_frame haveAtomic_ec :
  fun (u : Unit) => HaveAtomicExt u using errCoreProj
source_success_projection_frame haveDBM_ec :
  fun (u : Unit) => HaveDirtyBitModifierExt u using errCoreProj
source_success_projection_frame haltingAllowed_ec :
  fun (u : Unit) => HaltingAllowed u using errCoreProj
source_success_projection_frame thisInstrAddr_ec :
  fun (n : Nat) => ThisInstrAddr n using errCoreProj
source_success_projection_frame el2Enabled_ec :
  fun (u : Unit) => EL2Enabled u using errCoreProj
source_success_projection_frame haveNV2_ec :
  fun (u : Unit) => HaveNV2Ext u using errCoreProj
source_success_projection_frame haveRME_ec :
  fun (u : Unit) => HaveRME u using errCoreProj
source_success_projection_frame haveDF_ec :
  fun (u : Unit) => HaveDoubleFaultExt u using errCoreProj
source_success_projection_frame haveRAS_ec :
  fun (u : Unit) => HaveRASExt u using errCoreProj
source_success_projection_frame usingAArch32_ec :
  fun (u : Unit) => UsingAArch32 u using errCoreProj
source_success_projection_frame noFault1_ec :
  fun (acc : AccessDescriptor) => NoFault__1 acc using errCoreProj
source_success_projection_frame isExtSync1_ec :
  fun (f : FaultRecord) => IsExternalSyncAbort__1 f using errCoreProj
source_success_projection_frame isExtSyncTaken_ec :
  fun (m : PhysMemRetStatus) (w : Bool) (ad : AddressDescriptor) (sz : Int)
    (acc : AccessDescriptor) =>
    IsExternalAbortTakenSynchronously m w ad sz acc using errCoreProj
source_success_projection_frame effectiveTCF_ec :
  fun (el : BitVec 2) => AArch64_EffectiveTCF el using errCoreProj
source_success_projection_frame genDebugExc_ec :
  fun (u : Unit) => AArch64_GenerateDebugExceptions u using errCoreProj
source_success_projection_frame constrainBool_ec :
  fun (u : Unpredictable) => ConstrainUnpredictableBool u using errCoreProj
source_success_projection_frame constrain_ec :
  fun (u : Unpredictable) => ConstrainUnpredictable u using errCoreProj
source_success_projection_frame physMemTagRead_ec :
  fun (ad : AddressDescriptor) (acc : AccessDescriptor) =>
    PhysMemTagRead ad acc using errCoreProj
source_success_projection_frame s1TransRegime1_ec :
  fun (u : Unit) => S1TranslationRegime__1 u using errCoreProj
source_success_projection_frame ipaValid_ec :
  fun (f : FaultRecord) => IPAValid f using errCoreProj
source_success_projection_frame currSecState_ec :
  fun (u : Unit) => CurrentSecurityState u using errCoreProj

end IsaWitness.Std.Mem.MemReadOk
end
