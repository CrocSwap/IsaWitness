/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15Base
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! # Ok15MemLeavesA: memOutside15 for Mem_read non-debug leaves -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.occLabel_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_RC_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_SPESampleOpType_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBitVec_2_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBitVec_8_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBitVec_32_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBitVec_64_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBool_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bOpt_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bVec64_32_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bVecBool_32_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.abort_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.paMax_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.blockBbm_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.gpc_out15"

source_success_projection_frame accessIsTagChecked_out15 :
  fun (va : BitVec 64) (acc : AccessDescriptor) =>
    AArch64_AccessIsTagChecked va acc using memOutside15
source_success_projection_frame checkTag_out15 :
  fun (ad : AddressDescriptor) (acc : AccessDescriptor) (ptag : BitVec 4) =>
    AArch64_CheckTag ad acc ptag using memOutside15
source_success_projection_frame tagCheckFault_out15 :
  fun (va : BitVec 64) (acc : AccessDescriptor) =>
    AArch64_TagCheckFault va acc using memOutside15
source_success_projection_frame memHasTx_out15 :
  fun (ma : MemoryAttributes) =>
    MemHasTransactionalAccess ma using memOutside15
source_success_projection_frame speSampleLS_out15 :
  fun (isLoad : Bool) (acc : AccessDescriptor) (ad : AddressDescriptor) =>
    SPESampleLoadStore isLoad acc ad using memOutside15
source_success_projection_frame physMemRead_out15 :
  fun (ad : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor) (ti : Option TranslationInfo) =>
    PhysMemRead ad sz acc ti using memOutside15
source_success_projection_frame handleExtReadAbort_out15 :
  fun (st : PhysMemRetStatus) (ad : AddressDescriptor) (sz : Int) (acc : AccessDescriptor) =>
    HandleExternalReadAbort st ad sz acc using memOutside15
source_success_projection_frame alignFault_out15 :
  fun (acc : AccessDescriptor) => AlignmentFault acc using memOutside15
source_success_projection_frame bigEndian_out15 :
  fun (acctype : AccessType) => BigEndian acctype using memOutside15
source_success_projection_frame unalignedFaults_out15 :
  fun (acc : AccessDescriptor) (va : BitVec 64) (sz : Int) =>
    AArch64_UnalignedAccessFaults acc va sz using memOutside15

end IsaWitness.Std.Mem.CallFootprintOk
