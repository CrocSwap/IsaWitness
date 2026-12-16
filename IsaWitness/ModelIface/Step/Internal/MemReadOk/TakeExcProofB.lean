/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.TakeExcProof
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! # `MemReadOk.TakeExcProofB`: extra `Halt__1` / `CheckExceptionCatch` leaves -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
include hMF hSF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.SuccessFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk

namespace IsaWitness.Std.Mem.MemReadOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

#cache_walk_no_user ArmFull.Functions.ThisInstrAddr
#cache_walk_no_user ArmFull.Functions.Havev8p9Debug
#cache_walk_no_user ArmFull.Functions.ExternalRootInvasiveDebugEnabled
#cache_walk_no_user ArmFull.Functions.ExternalSecureInvasiveDebugEnabled
#cache_walk_no_user ArmFull.Functions.EDECCR_read
#cache_walk_no_user ArmFull.Functions.HaveExtendedECDebugEvents
#cache_walk_no_user ArmFull.Functions.Havev8p8Debug
#cache_walk_no_user ArmFull.Functions.SecurityStateAtEL

source_success_projection_frame thisInstrAddr_elTme :
  fun (n : Nat) => ThisInstrAddr n using elTmeProj
source_success_projection_frame haveRME_elTme :
  fun (u : Unit) => HaveRME u using elTmeProj
source_success_projection_frame havev8p9Debug_elTme :
  fun (u : Unit) => Havev8p9Debug u using elTmeProj
source_success_projection_frame extRootDebug_elTme :
  fun (u : Unit) => ExternalRootInvasiveDebugEnabled u using elTmeProj
source_success_projection_frame extSecDebug_elTme :
  fun (u : Unit) => ExternalSecureInvasiveDebugEnabled u using elTmeProj
source_success_projection_frame constrainBool_elTme :
  fun (c : Unpredictable) => ConstrainUnpredictableBool c using elTmeProj
source_success_projection_frame edeccrRead_elTme :
  fun (u : Unit) => EDECCR_read u using elTmeProj
source_success_projection_frame haveExtEC_elTme :
  fun (u : Unit) => HaveExtendedECDebugEvents u using elTmeProj
source_success_projection_frame havev8p8Debug_elTme :
  fun (u : Unit) => Havev8p8Debug u using elTmeProj
source_success_projection_frame secStateAtEL_elTme :
  fun (el : BitVec 2) => SecurityStateAtEL el using elTmeProj

source_success_projection_frame haveEL_errCore :
  fun (el : BitVec 2) => HaveEL el using errCoreProj
source_success_projection_frame elUsingAArch32_errCore :
  fun (el : BitVec 2) => ELUsingAArch32 el using errCoreProj

source_no_return takeExc_noRet : fun (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) => AArch64_TakeException el rec ret off

set_option isawitness.sourceFrame.noReturnFacts
  "IsaWitness.Std.Mem.MemReadOk.takeExc_noRet" in
source_no_return abort_noRet :
  fun (va : BitVec 64) (fault : FaultRecord) => AArch64_Abort va fault

source_no_return failTx_noRet :
  fun (cause : TMFailure) (retry : Bool) => FailTransaction cause retry

omit hMF hSF in
theorem takeExc_ec (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves errCoreProj
      (AArch64_TakeException el rec ret off) :=
  fun s v t h => (takeExc_noRet el rec ret off s v t h).elim

omit hMF hSF in
theorem abort_ec (va : BitVec 64) (f : FaultRecord) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves errCoreProj (AArch64_Abort va f) :=
  fun s v t h => (abort_noRet va f s v t h).elim

omit hMF hSF in
theorem failTx_ec (c : TMFailure) (r : Bool) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves errCoreProj (FailTransaction c r) :=
  fun s v t h => (failTx_noRet c r s v t h).elim

end IsaWitness.Std.Mem.MemReadOk
