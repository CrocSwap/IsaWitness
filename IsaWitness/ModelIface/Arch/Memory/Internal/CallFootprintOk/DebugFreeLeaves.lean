/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.OkInvTactic
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `CallFootprintOk.DebugFreeLeaves`: unconditional `dbg3Proj` framing for debug-free helpers

Proves unconditional `SuccessFrame.Preserves dbg3Proj` (and lifts to `OkInv (DebugEq b₀ w₀ c₀)`)
for the 32 direct debug-free monadic callees of the `AArch64_CheckDebug` chain, so `ok_inv` never
unfolds them when framing `AArch64_CheckDebug`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

source_success_projection_frame haveEL_dbg3 :
  fun (el : BitVec 2) => HaveEL el using dbg3Proj
source_success_projection_frame haveRME_dbg3 :
  fun (u : Unit) => HaveRME u using dbg3Proj
source_success_projection_frame haveAArch32_dbg3 :
  fun (u : Unit) => HaveAArch32 u using dbg3Proj
source_success_projection_frame have16bitVMID_dbg3 :
  fun (u : Unit) => Have16bitVMID u using dbg3Proj
source_success_projection_frame haveFeatABLE_dbg3 :
  fun (u : Unit) => HaveFeatABLE u using dbg3Proj
source_success_projection_frame haveV82Debug_dbg3 :
  fun (u : Unit) => HaveV82Debug u using dbg3Proj
source_success_projection_frame haveVirtHostExt_dbg3 :
  fun (u : Unit) => HaveVirtHostExt u using dbg3Proj
source_success_projection_frame el2Enabled_dbg3 :
  fun (u : Unit) => EL2Enabled u using dbg3Proj
source_success_projection_frame elUsingAArch32_dbg3 :
  fun (el : BitVec 2) => ELUsingAArch32 el using dbg3Proj
source_success_projection_frame usingAArch32_dbg3 :
  fun (u : Unit) => UsingAArch32 u using dbg3Proj
source_success_projection_frame currentSecState_dbg3 :
  fun (u : Unit) => CurrentSecurityState u using dbg3Proj
source_success_projection_frame isInHost_dbg3 :
  fun (u : Unit) => IsInHost u using dbg3Proj
source_success_projection_frame s1TransRegime1_dbg3 :
  fun (u : Unit) => S1TranslationRegime__1 u using dbg3Proj
source_success_projection_frame noFault1_dbg3 :
  fun (acc : AccessDescriptor) => NoFault__1 acc using dbg3Proj
source_success_projection_frame pcRead_dbg3 :
  fun (u : Unit) => PC_read u using dbg3Proj
source_success_projection_frame vttbrEL2Read_dbg3 :
  fun (u : Unit) => VTTBR_EL2_read u using dbg3Proj
source_success_projection_frame edscr2Read_dbg3 :
  fun (u : Unit) => EDSCR2_read u using dbg3Proj
source_success_projection_frame debugAddrTop_dbg3 :
  fun (u : Unit) => DebugAddrTop u using dbg3Proj
source_success_projection_frame unknownBit_dbg3 :
  fun (u : Unit) => __UNKNOWN_bit u using dbg3Proj
source_success_projection_frame unknownBits_dbg3 :
  fun (n : Nat) => __UNKNOWN_bits n using dbg3Proj
source_success_projection_frame undefConstraint_dbg3 :
  fun (l : ChoiceLabel) (u : Unit) => undefined_Constraint l u using dbg3Proj
source_success_projection_frame undefSecState_dbg3 :
  fun (l : ChoiceLabel) (u : Unit) => undefined_SecurityState l u using dbg3Proj
source_success_projection_frame constrainBool_dbg3 :
  fun (w : Unpredictable) => ConstrainUnpredictableBool w using dbg3Proj
source_success_projection_frame constrainInt_dbg3 :
  fun (lo hi : Int) (w : Unpredictable) => ConstrainUnpredictableInteger lo hi w using dbg3Proj
source_success_projection_frame c27bConstrainBP_dbg3 :
  fun (a c : Bool) => C27bConstrainBP a c using dbg3Proj
source_success_projection_frame checkValidStateMatch_dbg3 :
  fun (ssc : BitVec 2) (ssce hmc : BitVec 1) (pxc : BitVec 2) (isbp : Bool) =>
    CheckValidStateMatch ssc ssce hmc pxc isbp using dbg3Proj
source_success_projection_frame wpByteMatch_dbg3 :
  fun (n : Nat) (va : BitVec 64) => AArch64_WatchpointByteMatch n va using dbg3Proj
source_success_projection_frame haltOnBPWP_dbg3 :
  fun (u : Unit) => HaltOnBreakpointOrWatchpoint u using dbg3Proj
source_success_projection_frame genDebugExcFrom_dbg3 :
  fun (el : BitVec 2) (ss : SecurityState) (m : BitVec 1) =>
    AArch64_GenerateDebugExceptionsFrom el ss m using dbg3Proj
source_success_projection_frame genDebugExc_dbg3 :
  fun (u : Unit) => AArch64_GenerateDebugExceptions u using dbg3Proj
source_success_projection_frame halt_dbg3 :
  fun (r : BitVec 6) => Halt r using dbg3Proj

end IsaWitness.Std.Mem.CallFootprintOk
