/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15Base
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! # Ok15MemLeavesB: memOutside15 for TranslateAddress / Mem_read leaves -/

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

source_success_projection_frame transRegime_out15 :
  fun (el : BitVec 2) => TranslationRegime el using memOutside15
source_success_projection_frame getTSI_out15 :
  fun (reg : Regime) (ss : SecurityState) (acc : AccessDescriptor) (va : BitVec 64) (sz : Int) =>
    AArch64_GetTranslationStartInfo reg ss acc va sz using memOutside15
source_success_projection_frame startTrans_out15 :
  fun (tsi : TranslationStartInfo) => start_translation tsi using memOutside15
source_success_projection_frame endTrans_out15 :
  fun (ad : AddressDescriptor) => end_translation ad using memOutside15
source_success_projection_frame speStart_out15 :
  fun (p : Nat) => SPEStartCounter p using memOutside15
source_success_projection_frame speStop_out15 :
  fun (p : Nat) => SPEStopCounter p using memOutside15
source_success_projection_frame impdefBool_out15 :
  fun (s : String) => __IMPDEF_boolean s using memOutside15
source_success_projection_frame haveLSE2_out15 :
  fun (u : Unit) => HaveLSE2Ext u using memOutside15
source_success_projection_frame haveMTE2_out15 :
  fun (u : Unit) => HaveMTE2Ext u using memOutside15
source_success_projection_frame haveTME_out15 :
  fun (u : Unit) => HaveTME u using memOutside15
source_success_projection_frame allInAlignedQty_out15 :
  fun (va : BitVec 64) (sz q : Int) => AllInAlignedQuantity va sz q using memOutside15
source_success_projection_frame undefPMRS_out15 :
  fun (l : ChoiceLabel) (u : Unit) => undefined_PhysMemRetStatus l u using memOutside15

end IsaWitness.Std.Mem.CallFootprintOk
