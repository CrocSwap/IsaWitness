/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.TakeExcErrEl
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.TakeExcErrEl`: `AArch64_TakeException` error-path EL non-EL0 proof
-/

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

source_success_projection_frame elUsingAArch32_elTme :
  fun (el : BitVec 2) => ELUsingAArch32 el using elTmeProj
source_success_projection_frame haveFeatNMI_elTme :
  fun (u : Unit) => HaveFeatNMI u using elTmeProj
source_success_projection_frame sctlrRead1_elTme :
  fun (u : Unit) => SCTLR_read__1 u using elTmeProj
source_success_projection_frame havePAN_elTme : fun (u : Unit) => HavePANExt u using elTmeProj
source_success_projection_frame elIsInHost_elTme :
  fun (el : BitVec 2) => ELIsInHost el using elTmeProj
source_success_projection_frame haveUAO_elTme : fun (u : Unit) => HaveUAOExt u using elTmeProj
source_success_projection_frame haveBTI_elTme : fun (u : Unit) => HaveBTIExt u using elTmeProj
source_success_projection_frame haveSSBS_elTme : fun (u : Unit) => HaveSSBSExt u using elTmeProj
source_success_projection_frame haveMTE_elTme : fun (u : Unit) => HaveMTEExt u using elTmeProj
source_success_projection_frame elrSet1_elTme :
  fun (v : BitVec 64) => ELR_set__1 v using elTmeProj
source_success_projection_frame spsrSet_elTme : fun (v : BitVec 64) => SPSR_set v using elTmeProj
source_success_projection_frame vbarRead1_elTme : fun (u : Unit) => VBAR_read__1 u using elTmeProj
source_success_projection_frame branchTo_elTme :
  fun (t : BitVec 64) (bt : BranchType) (b : Bool) => BranchTo t bt b using elTmeProj
source_success_projection_frame takeUnmasked_elTme :
  fun (b : Bool) => TakeUnmaskedPhysicalSErrorInterrupts b using elTmeProj

end IsaWitness.Std.Mem.MemReadOk
