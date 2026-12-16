/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.DebugOk
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `CallFootprintOk.MemReadOkLeaves`: `dbg3Proj` leaves for `TranslateAddress` & `Mem_read`
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

source_success_projection_frame transRegime_dbg3 :
  fun (el : BitVec 2) => TranslationRegime el using dbg3Proj
source_success_projection_frame getTSI_dbg3 :
  fun (reg : Regime) (ss : SecurityState) (acc : AccessDescriptor) (va : BitVec 64) (sz : Int) =>
    AArch64_GetTranslationStartInfo reg ss acc va sz using dbg3Proj
source_success_projection_frame startTrans_dbg3 :
  fun (tsi : TranslationStartInfo) => start_translation tsi using dbg3Proj
source_success_projection_frame endTrans_dbg3 :
  fun (ad : AddressDescriptor) => end_translation ad using dbg3Proj
source_success_projection_frame speStart_dbg3 :
  fun (p : Nat) => SPEStartCounter p using dbg3Proj
source_success_projection_frame speStop_dbg3 :
  fun (p : Nat) => SPEStopCounter p using dbg3Proj
source_success_projection_frame impdefBool_dbg3 :
  fun (s : String) => __IMPDEF_boolean s using dbg3Proj
source_success_projection_frame haveLSE2_dbg3 :
  fun (u : Unit) => HaveLSE2Ext u using dbg3Proj
source_success_projection_frame haveMTE2_dbg3 :
  fun (u : Unit) => HaveMTE2Ext u using dbg3Proj
source_success_projection_frame haveTME_dbg3 :
  fun (u : Unit) => HaveTME u using dbg3Proj
source_success_projection_frame allInAlignedQty_dbg3 :
  fun (va : BitVec 64) (sz q : Int) => AllInAlignedQuantity va sz q using dbg3Proj
source_success_projection_frame undefPMRS_dbg3 :
  fun (l : ChoiceLabel) (u : Unit) => undefined_PhysMemRetStatus l u using dbg3Proj

end IsaWitness.Std.Mem.CallFootprintOk
