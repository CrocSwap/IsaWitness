/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.MemReadErrLeaves
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.MemReadErrLeavesB`: additional `NoUser` and `errCoreProj` leaves
-/

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk
public section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
set_option Elab.async false

#cache_walk_no_user ArmFull.Functions.EncodeGPCSC
#cache_walk_no_user ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom
#cache_walk_no_user ArmFull.Functions.HaveLRCPC3Ext
#cache_walk_no_user ArmFull.Functions.EncodeLDFSC
#cache_walk_no_user ArmFull.Functions.S1TranslationRegime__1

namespace IsaWitness.Std.Mem.MemReadOk

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.MemReadOk.occLabel_errCore,\
   IsaWitness.Std.Mem.MemReadOk.takeExc_ec,\
   IsaWitness.Std.Mem.MemReadOk.abort_ec,\
   IsaWitness.Std.Mem.MemReadOk.failTx_ec"

source_success_projection_frame encodeGPCSC_ec :
  fun (g : GPCFRecord) => EncodeGPCSC g using errCoreProj
source_success_projection_frame genDebugExcFrom_ec :
  fun (el : BitVec 2) (ss : SecurityState) (m : BitVec 1) =>
    AArch64_GenerateDebugExceptionsFrom el ss m using errCoreProj
source_success_projection_frame haveLRCPC3_ec :
  fun (u : Unit) => HaveLRCPC3Ext u using errCoreProj
source_success_projection_frame encodeLDFSC_ec :
  fun (f : Fault) (lvl : Int) => EncodeLDFSC f lvl using errCoreProj
source_success_projection_frame accessIsTagChecked_ec :
  fun (va : BitVec 64) (acc : AccessDescriptor) =>
    AArch64_AccessIsTagChecked va acc using errCoreProj
source_success_projection_frame speSampleLS_ec :
  fun (l : Bool) (acc : AccessDescriptor) (ad : AddressDescriptor) =>
    SPESampleLoadStore l acc ad using errCoreProj
source_success_projection_frame physMemRead_ec :
  fun (ad : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor) (ti : Option TranslationInfo) =>
    PhysMemRead ad sz acc ti using errCoreProj
source_success_projection_frame alignFault_ec :
  fun (acc : AccessDescriptor) => AlignmentFault acc using errCoreProj
source_success_projection_frame bigEndian_ec :
  fun (acc : AccessType) => BigEndian acc using errCoreProj
source_success_projection_frame unalignedFaults_ec :
  fun (acc : AccessDescriptor) (va : BitVec 64) (sz : Int) =>
    AArch64_UnalignedAccessFaults acc va sz using errCoreProj
source_success_projection_frame transRegime_ec :
  fun (el : BitVec 2) => TranslationRegime el using errCoreProj
source_success_projection_frame getTSI_ec :
  fun (reg : Regime) (ss : SecurityState) (acc : AccessDescriptor) (va : BitVec 64) (sz : Int) =>
    AArch64_GetTranslationStartInfo reg ss acc va sz using errCoreProj
source_success_projection_frame startTrans_ec :
  fun (i : TranslationStartInfo) => start_translation i using errCoreProj
source_success_projection_frame endTrans_ec :
  fun (ad : AddressDescriptor) => end_translation ad using errCoreProj
source_success_projection_frame speStart_ec :
  fun (i : Nat) => SPEStartCounter i using errCoreProj
source_success_projection_frame speStop_ec :
  fun (i : Nat) => SPEStopCounter i using errCoreProj
source_success_projection_frame impdefBool_ec :
  fun (s : String) => __IMPDEF_boolean s using errCoreProj
source_success_projection_frame haveLSE2_ec :
  fun (u : Unit) => HaveLSE2Ext u using errCoreProj
source_success_projection_frame haveMTE2_ec :
  fun (u : Unit) => HaveMTE2Ext u using errCoreProj
source_success_projection_frame allInAlignedQty_ec :
  fun (a : BitVec 64) (sz : Int) (q : Int) => AllInAlignedQuantity a sz q using errCoreProj

end IsaWitness.Std.Mem.MemReadOk
end
