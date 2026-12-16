/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.MemReadErrDebug
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.MemReadErrS2`: `errCoreProj` frames for `GPC`, `AArch64_S2Walk`, `AArch64_S2Translate`
-/

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame
public section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace IsaWitness.Std.Mem.MemReadOk

omit hMF hSF in
theorem paMax_ec (u : Unit) : Preserves errCoreProj (AArch64_PAMax u) := by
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

omit hMF in
theorem blockBbm_ec (u : Unit) : Preserves errCoreProj (AArch64_BlockBBMSupportLevel u) := by
  intro s v t h
  have h1 : (__IMPDEF_integer "Block BBM support level" : SailM Int) =
      readReg Register.__block_bbm_implemented := by
    unfold __IMPDEF_integer ImpDefInt
    simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
  unfold AArch64_BlockBBMSupportLevel HaveBlockBBM at h
  rw [h1] at h
  change EStateM.bind (IsFeatureImplemented Feature.FEAT_BBM) _ s = .ok v t at h
  rw [EStateM.bind, IsaWitness.Std.Exception.isFeatureImplemented_run] at h
  cases hb : featureAt s.regs .FEAT_BBM <;> rw [hb] at h <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      __UNKNOWN_integer, undefined_int_at, PreSail.undefined_int_at, PreSail.chooseAt,
      bind, EStateM.bind, occLabel, PreSail.occLabel, readReg, PreSail.readReg, get, getThe,
      MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, EStateM.Result.ok.injEq] at h <;>
    (rcases h with ⟨_, rfl⟩; rfl)

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.MemReadOk.occLabel_errCore,\
   IsaWitness.Std.Mem.MemReadOk.takeExc_ec,\
   IsaWitness.Std.Mem.MemReadOk.abort_ec,\
   IsaWitness.Std.Mem.MemReadOk.failTx_ec,\
   IsaWitness.Std.Mem.MemReadOk.paMax_ec,\
   IsaWitness.Std.Mem.MemReadOk.blockBbm_ec" in
source_success_projection_frame gpc_ec :
  fun (ad : AddressDescriptor) (acc : AccessDescriptor) =>
    GranuleProtectionCheck ad acc using errCoreProj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.MemReadOk.occLabel_errCore,\
   IsaWitness.Std.Mem.MemReadOk.takeExc_ec,\
   IsaWitness.Std.Mem.MemReadOk.abort_ec,\
   IsaWitness.Std.Mem.MemReadOk.failTx_ec,\
   IsaWitness.Std.Mem.MemReadOk.paMax_ec,\
   IsaWitness.Std.Mem.MemReadOk.blockBbm_ec,\
   IsaWitness.Std.Mem.MemReadOk.gpc_ec" in
source_success_projection_frame s2Walk_ec :
  fun (x0 : FaultRecord) (x1 : AddressDescriptor) (x2 : S2TTWParams) (x3 : AccessDescriptor)
      (x4 : Option Int) (x5 : Nat) =>
    AArch64_S2Walk x0 x1 x2 x3 x4 x5 using errCoreProj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.MemReadOk.occLabel_errCore,\
   IsaWitness.Std.Mem.MemReadOk.takeExc_ec,\
   IsaWitness.Std.Mem.MemReadOk.abort_ec,\
   IsaWitness.Std.Mem.MemReadOk.failTx_ec,\
   IsaWitness.Std.Mem.MemReadOk.paMax_ec,\
   IsaWitness.Std.Mem.MemReadOk.blockBbm_ec,\
   IsaWitness.Std.Mem.MemReadOk.gpc_ec,\
   IsaWitness.Std.Mem.MemReadOk.s2Walk_ec" in
source_success_projection_frame s2Translate_ec :
  fun (x0 : FaultRecord) (x1 : AddressDescriptor) (x2 : Bool) (x3 : Option Int) (x4 : Bool)
      (x5 : AccessDescriptor) =>
    AArch64_S2Translate x0 x1 x2 x3 x4 x5 using errCoreProj

end IsaWitness.Std.Mem.MemReadOk
end
