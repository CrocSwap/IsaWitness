/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.NonDebugLeaves
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `CallFootprintOk.TstateMdscr`: unconditional OK-path framing of `TSTATE` and `MDSCR_EL1`

Proves unconditionally that `Mem_read` and `Mem_read__1` never write `TSTATE` or `MDSCR_EL1` on
any `.ok` return (`SuccessFrame.Preserves tmProj`): every write to `TSTATE` or `MDSCR_EL1` in the
memory-read closure lies strictly inside the error-only (`NeverReturns`) subtrees
`FailTransaction`, `AArch64_Abort`, `AArch32_Abort`, and `AArch64_TakeException`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

/-- Projection onto `TSTATE` and `MDSCR_EL1` (the two error-path-only `cfgLocs` overlaps). -/
def tmProj (s : State) := (s.regs.TSTATE, s.regs.bank_BitVec_64 .MDSCR_EL1)

private theorem tm_of_cfg5 {α : Type} {m : SailM α} (h : Preserves cfg5Proj m) :
    Preserves tmProj m := by
  intro s v t hm
  have h5 := h s v t hm
  exact congrArg (fun p => (p.1, p.2.1)) h5

theorem abort_tm (va : BitVec 64) (fault : FaultRecord) :
    Preserves tmProj (AArch64_Abort va fault) := tm_of_cfg5 (abort_cfg5 va fault)

theorem a32Abort_tm (va : BitVec 32) (fault : FaultRecord) :
    Preserves tmProj (AArch32_Abort va fault) := tm_of_cfg5 (a32Abort_cfg5 va fault)

theorem takeExc_tm (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    Preserves tmProj (AArch64_TakeException el rec ret off) :=
  tm_of_cfg5 (takeExc_cfg5 el rec ret off)

theorem failTx_tm (cause : TMFailure) (retry : Bool) :
    Preserves tmProj (FailTransaction cause retry) := tm_of_cfg5 (failTx_cfg5 cause retry)

theorem gpc_tm (ad : AddressDescriptor) (acc : AccessDescriptor) :
    Preserves tmProj (GranuleProtectionCheck ad acc) := tm_of_cfg5 (gpc_cfg5 ad acc)

theorem fullTranslate_tm (va : BitVec 64) (acc : AccessDescriptor) (a : Bool) :
    Preserves tmProj (AArch64_FullTranslate va acc a) := tm_of_cfg5 (fullTranslate_cfg5 va acc a)

theorem accessIsTagChecked_tm (va : BitVec 64) (acc : AccessDescriptor) :
    Preserves tmProj (AArch64_AccessIsTagChecked va acc) :=
  tm_of_cfg5 (accessIsTagChecked_cfg5 va acc)

theorem checkTag_tm (ad : AddressDescriptor) (acc : AccessDescriptor) (ptag : BitVec 4) :
    Preserves tmProj (AArch64_CheckTag ad acc ptag) := tm_of_cfg5 (checkTag_cfg5 ad acc ptag)

theorem tagCheckFault_tm (va : BitVec 64) (acc : AccessDescriptor) :
    Preserves tmProj (AArch64_TagCheckFault va acc) := tm_of_cfg5 (tagCheckFault_cfg5 va acc)

theorem memHasTx_tm (ma : MemoryAttributes) :
    Preserves tmProj (MemHasTransactionalAccess ma) := tm_of_cfg5 (memHasTx_cfg5 ma)

theorem speSampleLS_tm (isLoad : Bool) (acc : AccessDescriptor) (ad : AddressDescriptor) :
    Preserves tmProj (SPESampleLoadStore isLoad acc ad) :=
  tm_of_cfg5 (speSampleLS_cfg5 isLoad acc ad)

theorem physMemRead_tm (ad : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) :
    Preserves tmProj (PhysMemRead ad sz acc ti) := tm_of_cfg5 (physMemRead_cfg5 ad sz acc ti)

theorem handleExtReadAbort_tm (st : PhysMemRetStatus) (ad : AddressDescriptor) (sz : Int)
    (acc : AccessDescriptor) :
    Preserves tmProj (HandleExternalReadAbort st ad sz acc) :=
  tm_of_cfg5 (handleExtReadAbort_cfg5 st ad sz acc)

theorem alignFault_tm (acc : AccessDescriptor) :
    Preserves tmProj (AlignmentFault acc) := tm_of_cfg5 (alignFault_cfg5 acc)

theorem bigEndian_tm (acctype : AccessType) :
    Preserves tmProj (BigEndian acctype) := tm_of_cfg5 (bigEndian_cfg5 acctype)

theorem unalignedFaults_tm (acc : AccessDescriptor) (va : BitVec 64) (sz : Int) :
    Preserves tmProj (AArch64_UnalignedAccessFaults acc va sz) :=
  tm_of_cfg5 (unalignedFaults_cfg5 acc va sz)

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_tm" in
source_success_projection_frame checkDebug_tm :
  fun (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) =>
    AArch64_CheckDebug va acc sz using tmProj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.gpc_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.fullTranslate_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.checkDebug_tm" in
source_success_projection_frame translate_tm :
  fun (va : BitVec 64) (acc : AccessDescriptor) (a : Bool) (sz : Int) =>
    AArch64_TranslateAddress va acc a sz using tmProj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.translate_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.accessIsTagChecked_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.checkTag_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.tagCheckFault_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.memHasTx_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.speSampleLS_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.physMemRead_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.handleExtReadAbort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.alignFault_tm" in
source_success_projection_frame memSingleRead1_tm :
  fun (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (a b : Bool) =>
    AArch64_MemSingle_read__1 va sz acc a b using tmProj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.memSingleRead1_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.alignFault_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.bigEndian_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.unalignedFaults_tm" in
source_success_projection_frame memRead_tm :
  fun (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) =>
    Mem_read va sz acc using tmProj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.memSingleRead1_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.alignFault_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.bigEndian_tm,\
   IsaWitness.Std.Mem.CallFootprintOk.unalignedFaults_tm" in
source_success_projection_frame memReadP_tm :
  fun (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool) =>
    Mem_read__1 va sz acc ispair using tmProj

end IsaWitness.Std.Mem.CallFootprintOk
