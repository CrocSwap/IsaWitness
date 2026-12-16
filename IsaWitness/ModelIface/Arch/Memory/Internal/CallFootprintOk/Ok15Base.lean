/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.NoRet
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `CallFootprintOk.Ok15Base`: 15-location OK-path footprint and base lemmas

Defines `memReadOkWrites15` (the 15 non-architectural registers written on OK paths of
`Mem_read` / `Mem_read__1`: `RC`, `SPESample*`, `EDWAR`, `GICC_CTLR`, `InGuardedPage`,
`__GIC_Active`, `__GIC_Pending`), `memOutside15 := outside memReadOkWrites15`, `halt_noRet`,
the `SuccessFrame.Preserves memOutside15` write-leaf lemmas, and `paMax_out15` / `blockBbm_out15`
/ `gpc_out15`.
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

omit hMF in
/-- Exact 19 non-architectural / async-tag-fault registers
written on OK paths of `Mem_read` / `Mem_read__1`.
Disjoint from `cfgLocs`, `EDSCR`, `DLR_EL0`, `DSPSR_EL0`, `MDCCSR_EL0`, `PSTATE`, GPRs, etc. -/
def memReadOkWrites15 : List Loc :=
  [ .field .RC, .field .SPESampleOpType,
    .bBitVec_2 .SPESampleClass, .bBitVec_8 .SPESampleSubclass,
    .bBitVec_32 .GICC_CTLR, .bBitVec_64 .EDWAR,
    .bBitVec_64 .TFSRE0_EL1, .bBitVec_64 .TFSR_EL1, .bBitVec_64 .TFSR_EL2, .bBitVec_64 .TFSR_EL3,
    .bBool .InGuardedPage, .bBool .SPESampleInstIsNV2, .bBool .SPESampleSubclassValid,
    .bOption_InterruptID .__GIC_Active, .bOption_InterruptID .__GIC_Pending,
    .bVector_BitVec_64_32 .SPESampleAddress,
    .bVector_Bool_32 .SPESampleAddressValid,
    .bVector_Bool_32 .SPESampleCounterPending,
    .bVector_Bool_32 .SPESampleCounterValid ]

omit hMF in
/-- Projection onto all register locations disjoint from `memReadOkWrites15`. -/
def memOutside15 :
    State → { l : Loc // ∀ w ∈ memReadOkWrites15, w.overlaps l = false } → Regs :=
  outside memReadOkWrites15

omit hMF in
theorem abort_out15 (va : BitVec 64) (fault : FaultRecord) :
    Preserves memOutside15 (AArch64_Abort va fault) :=
  fun s v t h => (abort_noRet va fault s v t h).elim

omit hMF in
theorem a32Abort_out15 (va : BitVec 32) (fault : FaultRecord) :
    Preserves memOutside15 (AArch32_Abort va fault) :=
  fun s v t h => (a32Abort_noRet va fault s v t h).elim

omit hMF in
theorem takeExc_out15 (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    Preserves memOutside15 (AArch64_TakeException el rec ret off) :=
  fun s v t h => (takeExc_noRet el rec ret off s v t h).elim

omit hMF in
theorem failTx_out15 (cause : TMFailure) (retry : Bool) :
    Preserves memOutside15 (FailTransaction cause retry) :=
  fun s v t h => (failTx_noRet cause retry s v t h).elim

theorem occLabel_out15 (site : Nat) :
    Preserves memOutside15 (PreSail.occLabel site : SailM ChoiceLabel) :=
  fun s v t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (occLabel_outside memReadOkWrites15 site) s t v h

theorem writeReg_RC_out15 (v : Vector (BitVec 64) 5) :
    Preserves memOutside15 (PreSail.writeReg Register.RC v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_RC memReadOkWrites15 v (by decide)) s t u h

theorem writeReg_SPESampleOpType_out15 (v : OpType) :
    Preserves memOutside15 (PreSail.writeReg Register.SPESampleOpType v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_SPESampleOpType memReadOkWrites15 v (by decide)) s t u h

theorem writeReg_bBitVec_2_out15 (k : Bank_BitVec_2) (v : BitVec 2)
    (hk : Loc.bBitVec_2 k ∈ memReadOkWrites15) :
    Preserves memOutside15 (PreSail.writeReg (Regs.ref_BitVec_2 k) v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_bBitVec_2 memReadOkWrites15 k v hk) s t u h

theorem writeReg_bBitVec_8_out15 (k : Bank_BitVec_8) (v : BitVec 8)
    (hk : Loc.bBitVec_8 k ∈ memReadOkWrites15) :
    Preserves memOutside15 (PreSail.writeReg (Regs.ref_BitVec_8 k) v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_bBitVec_8 memReadOkWrites15 k v hk) s t u h

theorem writeReg_bBitVec_32_out15 (k : Bank_BitVec_32) (v : BitVec 32)
    (hk : Loc.bBitVec_32 k ∈ memReadOkWrites15) :
    Preserves memOutside15 (PreSail.writeReg (Regs.ref_BitVec_32 k) v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_bBitVec_32 memReadOkWrites15 k v hk) s t u h

theorem writeReg_bBitVec_64_out15 (k : Bank_BitVec_64) (v : BitVec 64)
    (hk : Loc.bBitVec_64 k ∈ memReadOkWrites15) :
    Preserves memOutside15 (PreSail.writeReg (Regs.ref_BitVec_64 k) v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_bBitVec_64 memReadOkWrites15 k v hk) s t u h

theorem writeReg_bBool_out15 (k : Bank_Bool) (v : Bool)
    (hk : Loc.bBool k ∈ memReadOkWrites15) :
    Preserves memOutside15 (PreSail.writeReg (Regs.ref_Bool k) v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_bBool memReadOkWrites15 k v hk) s t u h

theorem writeReg_bOpt_out15 (k : Bank_Option_InterruptID) (v : Option InterruptID)
    (hk : Loc.bOption_InterruptID k ∈ memReadOkWrites15) :
    Preserves memOutside15 (PreSail.writeReg (Regs.ref_Option_InterruptID k) v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_bOption_InterruptID memReadOkWrites15 k v hk) s t u h

theorem writeReg_bVec64_32_out15 (k : Bank_Vector_BitVec_64_32) (v : Vector (BitVec 64) 32)
    (hk : Loc.bVector_BitVec_64_32 k ∈ memReadOkWrites15) :
    Preserves memOutside15
      (PreSail.writeReg (Regs.ref_Vector_BitVec_64_32 k) v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_bVector_BitVec_64_32 memReadOkWrites15 k v hk) s t u h

theorem writeReg_bVecBool_32_out15 (k : Bank_Vector_Bool_32) (v : Vector Bool 32)
    (hk : Loc.bVector_Bool_32 k ∈ memReadOkWrites15) :
    Preserves memOutside15 (PreSail.writeReg (Regs.ref_Vector_Bool_32 k) v : SailM PUnit) :=
  fun s u t h => Kit.Core.ObservationFrame.success_projection memOutside15 _
    (writeReg_bVector_Bool_32 memReadOkWrites15 k v hk) s t u h

omit hMF in
theorem paMax_out15 (u : Unit) : Preserves memOutside15 (AArch64_PAMax u) := by
  intro s v t h
  unfold AArch64_PAMax __IMPDEF_integer ImpDefInt at h
  simp only [beq_iff_eq, String.reduceEq, ↓reduceIte, bind, EStateM.bind, readReg,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    ArmFull.assert, PreSail.assert] at h
  split at h
  · rename_i a heq
    split at heq
    · simp only [EStateM.pure] at heq; cases heq; cases h; rfl
    · simp only [throw] at heq; cases heq
  · cases h

source_success_projection_frame haveBlockBBM_out15 :
  fun (u : Unit) => HaveBlockBBM u using memOutside15

theorem blockBbm_out15 (u : Unit) : Preserves memOutside15 (AArch64_BlockBBMSupportLevel u) := by
  intro s v t h
  have h1 : (__IMPDEF_integer "Block BBM support level" : SailM Int) =
      readReg Register.__block_bbm_implemented := by
    unfold __IMPDEF_integer ImpDefInt
    simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
  unfold AArch64_BlockBBMSupportLevel at h
  rw [h1] at h
  have hbbm : Preserves memOutside15 (do
      let w__0 ← HaveBlockBBM ()
      if (!w__0 : Bool) then __UNKNOWN_integer ()
      else readReg Register.__block_bbm_implemented) := by
    refine bind_preserves memOutside15 _ _ (haveBlockBBM_out15 ()) (fun b => ?_)
    split
    · intro a r a' hr
      unfold __UNKNOWN_integer undefined_int_at PreSail.undefined_int_at PreSail.chooseAt at hr
      simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, get, getThe, MonadStateOf.get,
        EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
        pure, EStateM.pure] at hr
      cases hr; rfl
    · intro a r a' hr
      simp only [readReg, PreSail.readReg, get, getThe, MonadStateOf.get] at hr
      cases hr; rfl
  exact hbbm s v t h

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
   IsaWitness.Std.Mem.CallFootprintOk.blockBbm_out15" in
source_success_projection_frame gpc_out15 :
  fun (pa : AddressDescriptor) (acc : AccessDescriptor) => GranuleProtectionCheck pa acc
  using memOutside15

end IsaWitness.Std.Mem.CallFootprintOk
