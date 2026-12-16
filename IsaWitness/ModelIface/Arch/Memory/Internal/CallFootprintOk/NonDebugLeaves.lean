/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.S1FullOk
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `CallFootprintOk.NonDebugLeaves`: unconditional OK-path `cfg5Proj` framing on non-debug leaves

Proves unconditional `SuccessFrame.Preserves cfg5Proj` for the non-debug helper leaves of
`Mem_read` and `Mem_read__1`: `AArch64_AccessIsTagChecked`, `AArch64_CheckTag`,
`AArch64_TagCheckFault`, `MemHasTransactionalAccess`, `SPESampleLoadStore`, `PhysMemRead`,
`HandleExternalReadAbort`, `AlignmentFault`, `BigEndian`, and `AArch64_UnalignedAccessFaults`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.paMax_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.blockBBM_cfg5" in
source_success_projection_frame accessIsTagChecked_cfg5 :
  fun (va : BitVec 64) (acc : AccessDescriptor) =>
    AArch64_AccessIsTagChecked va acc using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5" in
source_success_projection_frame checkTag_cfg5 :
  fun (ad : AddressDescriptor) (acc : AccessDescriptor) (ptag : BitVec 4) =>
    AArch64_CheckTag ad acc ptag using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5" in
source_success_projection_frame tagCheckFault_cfg5 :
  fun (va : BitVec 64) (acc : AccessDescriptor) =>
    AArch64_TagCheckFault va acc using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5" in
source_success_projection_frame memHasTx_cfg5 :
  fun (ma : MemoryAttributes) =>
    MemHasTransactionalAccess ma using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5" in
source_success_projection_frame speSampleLS_cfg5 :
  fun (isLoad : Bool) (acc : AccessDescriptor) (ad : AddressDescriptor) =>
    SPESampleLoadStore isLoad acc ad using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5" in
source_success_projection_frame physMemRead_cfg5 :
  fun (ad : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor) (ti : Option TranslationInfo) =>
    PhysMemRead ad sz acc ti using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5" in
source_success_projection_frame handleExtReadAbort_cfg5 :
  fun (st : PhysMemRetStatus) (ad : AddressDescriptor) (sz : Int) (acc : AccessDescriptor) =>
    HandleExternalReadAbort st ad sz acc using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5" in
source_success_projection_frame alignFault_cfg5 :
  fun (acc : AccessDescriptor) => AlignmentFault acc using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5" in
source_success_projection_frame bigEndian_cfg5 :
  fun (acctype : AccessType) => BigEndian acctype using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5" in
source_success_projection_frame unalignedFaults_cfg5 :
  fun (acc : AccessDescriptor) (va : BitVec 64) (sz : Int) =>
    AArch64_UnalignedAccessFaults acc va sz using cfg5Proj

end IsaWitness.Std.Mem.CallFootprintOk
