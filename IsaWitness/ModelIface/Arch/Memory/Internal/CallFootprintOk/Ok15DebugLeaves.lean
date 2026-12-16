/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15Base
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! # Ok15DebugLeaves: memOutside15 framing for debug-free helpers -/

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

source_success_projection_frame haveEL_out15 :
  fun (el : BitVec 2) => HaveEL el using memOutside15
source_success_projection_frame haveRME_out15 :
  fun (u : Unit) => HaveRME u using memOutside15
source_success_projection_frame haveAArch32_out15 :
  fun (u : Unit) => HaveAArch32 u using memOutside15
source_success_projection_frame have16bitVMID_out15 :
  fun (u : Unit) => Have16bitVMID u using memOutside15
source_success_projection_frame haveFeatABLE_out15 :
  fun (u : Unit) => HaveFeatABLE u using memOutside15
source_success_projection_frame haveV82Debug_out15 :
  fun (u : Unit) => HaveV82Debug u using memOutside15
source_success_projection_frame haveVirtHostExt_out15 :
  fun (u : Unit) => HaveVirtHostExt u using memOutside15
source_success_projection_frame el2Enabled_out15 :
  fun (u : Unit) => EL2Enabled u using memOutside15
source_success_projection_frame elUsingAArch32_out15 :
  fun (el : BitVec 2) => ELUsingAArch32 el using memOutside15
source_success_projection_frame usingAArch32_out15 :
  fun (u : Unit) => UsingAArch32 u using memOutside15
source_success_projection_frame currentSecState_out15 :
  fun (u : Unit) => CurrentSecurityState u using memOutside15
source_success_projection_frame isInHost_out15 :
  fun (u : Unit) => IsInHost u using memOutside15
source_success_projection_frame s1TransRegime1_out15 :
  fun (u : Unit) => S1TranslationRegime__1 u using memOutside15
source_success_projection_frame noFault1_out15 :
  fun (acc : AccessDescriptor) => NoFault__1 acc using memOutside15
source_success_projection_frame pcRead_out15 :
  fun (u : Unit) => PC_read u using memOutside15
source_success_projection_frame vttbrEL2Read_out15 :
  fun (u : Unit) => VTTBR_EL2_read u using memOutside15
source_success_projection_frame edscr2Read_out15 :
  fun (u : Unit) => EDSCR2_read u using memOutside15
source_success_projection_frame debugAddrTop_out15 :
  fun (u : Unit) => DebugAddrTop u using memOutside15
source_success_projection_frame unknownBit_out15 :
  fun (u : Unit) => __UNKNOWN_bit u using memOutside15
source_success_projection_frame unknownBits_out15 :
  fun (n : Nat) => __UNKNOWN_bits n using memOutside15
source_success_projection_frame undefConstraint_out15 :
  fun (l : ChoiceLabel) (u : Unit) => undefined_Constraint l u using memOutside15
source_success_projection_frame undefSecState_out15 :
  fun (l : ChoiceLabel) (u : Unit) => undefined_SecurityState l u using memOutside15
source_success_projection_frame constrainBool_out15 :
  fun (w : Unpredictable) => ConstrainUnpredictableBool w using memOutside15
source_success_projection_frame constrainInt_out15 :
  fun (lo hi : Int) (w : Unpredictable) => ConstrainUnpredictableInteger lo hi w using memOutside15
source_success_projection_frame c27bConstrainBP_out15 :
  fun (a c : Bool) => C27bConstrainBP a c using memOutside15
source_success_projection_frame checkValidStateMatch_out15 :
  fun (ssc : BitVec 2) (ssce hmc : BitVec 1) (pxc : BitVec 2) (isbp : Bool) =>
    CheckValidStateMatch ssc ssce hmc pxc isbp using memOutside15
source_success_projection_frame wpByteMatch_out15 :
  fun (n : Nat) (va : BitVec 64) => AArch64_WatchpointByteMatch n va using memOutside15
source_success_projection_frame haltOnBPWP_out15 :
  fun (u : Unit) => HaltOnBreakpointOrWatchpoint u using memOutside15
source_success_projection_frame genDebugExcFrom_out15 :
  fun (el : BitVec 2) (ss : SecurityState) (m : BitVec 1) =>
    AArch64_GenerateDebugExceptionsFrom el ss m using memOutside15
source_success_projection_frame genDebugExc_out15 :
  fun (u : Unit) => AArch64_GenerateDebugExceptions u using memOutside15
source_success_projection_frame halt_out15 :
  fun (r : BitVec 6) => Halt r using memOutside15

end IsaWitness.Std.Mem.CallFootprintOk
