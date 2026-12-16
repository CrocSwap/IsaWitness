/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.MemReadErrEl
import IsaWitness.ModelIface.Step.Internal.MemReadOk.ErrElTactic
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.MemWriteErrEl`: `ExcNonEl0 MemErrCtx` for `Mem_set`, `Mem_set__1`, `Mem_set__2`

Proves that under `MemErrCtx` (`FEAT_TME = false`, not halted, `EDSCR.HDE = 0`, AArch64), any
`Error_ExceptionTaken ()` raised by `Mem_set`, `Mem_set__1`, or `Mem_set__2` lands at
`t.regs.PSTATE.EL ≠ 0#2`.
-/

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.SuccessFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Exception
public section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.unusedSectionVars false

#cache_walk_no_user ArmFull.Functions.PhysMemWrite

namespace IsaWitness.Std.Mem.MemReadOk

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.MemReadOk.occLabel_errCore,\
   IsaWitness.Std.Mem.MemReadOk.takeExc_ec,\
   IsaWitness.Std.Mem.MemReadOk.abort_ec,\
   IsaWitness.Std.Mem.MemReadOk.failTx_ec"

source_success_projection_frame physMemWrite_ec :
  fun (ad : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor)
      (ti : Option TranslationInfo) (v : BitVec (8 * sz)) =>
    PhysMemWrite ad sz acc ti v using errCoreProj

private theorem memErrCtx_of_errCore_w {s t : State} (h : errCoreProj t = errCoreProj s)
    (hs : MemErrCtx s) : MemErrCtx t := by
  refine ⟨errCtx_of_errCore h hs.1, ?_⟩
  have hfi : t.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.1) h
  unfold featureAt; rw [hfi]; exact hs.2

private abbrev liftEW {α : Type} {m : SailM α}
    (hnu : NoUser m) (hpr : Preserves errCoreProj m) : ExcNonEl0 MemErrCtx m :=
  ExcNonEl0.of_noUser_okInv hnu (fun s v t hs hm => memErrCtx_of_errCore_w (hpr s v t hm) hs)

private theorem bind_haveTME_mw {β : Type} (f : Bool → SailM β)
    (hf : ExcNonEl0 MemErrCtx (f false)) :
    ExcNonEl0 MemErrCtx (Bind.bind (m := SailM) (HaveTME ()) f) := by
  intro s hs
  change (match EStateM.bind (HaveTME ()) f s with
    | .ok _ t => MemErrCtx t
    | .error e t => e = .User (.Error_ExceptionTaken ()) → t.regs.PSTATE.EL ≠ 0#2)
  rw [EStateM.bind]
  have h : HaveTME () s = .ok false s := by
    unfold HaveTME; rw [IsaWitness.Std.Exception.isFeatureImplemented_run, hs.2]
  rw [h]
  exact hf s hs

private theorem occLabel_mw (k : Nat) : ExcNonEl0 MemErrCtx (occLabel k : SailM ChoiceLabel) :=
  fun _ hs => hs

private theorem preOccLabel_mw (k : Nat) :
    ExcNonEl0 MemErrCtx (PreSail.occLabel k : SailM ChoiceLabel) :=
  fun _ hs => hs

private theorem unknown_bits_mw (n : Nat) :
    ExcNonEl0 MemErrCtx (__UNKNOWN_bits n : SailM (BitVec n)) := by
  intro s hs
  unfold __UNKNOWN_bits undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt
  simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, Functor.map, EStateM.map, get, getThe,
    MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure,
    EStateM.pure]
  exact hs

private theorem undef_constraint_mw (l : ChoiceLabel) :
    ExcNonEl0 MemErrCtx (undefined_Constraint l ()) := by
  intro s hs
  unfold undefined_Constraint internal_pick_at PreSail.internal_pick_at PreSail.chooseAt
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact hs

private theorem accessIsTagChecked_mw (va : BitVec 64) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (AArch64_AccessIsTagChecked va acc) :=
  liftEW (NoUserActions.ArmFull.Functions.AArch64_AccessIsTagChecked va acc)
    (accessIsTagChecked_ec va acc)

private theorem speSampleLS_mw (l : Bool) (acc : AccessDescriptor) (ad : AddressDescriptor) :
    ExcNonEl0 MemErrCtx (SPESampleLoadStore l acc ad) :=
  liftEW (NoUserActions.ArmFull.Functions.SPESampleLoadStore l acc ad) (speSampleLS_ec l acc ad)

private theorem physMemWrite_mw (ad : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (v : BitVec (8 * sz)) :
    ExcNonEl0 MemErrCtx (PhysMemWrite ad sz acc ti v) :=
  liftEW (NoUserActions.ArmFull.Functions.PhysMemWrite ad sz acc ti v)
    (physMemWrite_ec ad sz acc ti v)

private theorem alignFault_mw (acc : AccessDescriptor) : ExcNonEl0 MemErrCtx (AlignmentFault acc) :=
  liftEW (NoUserActions.ArmFull.Functions.AlignmentFault acc) (alignFault_ec acc)

private theorem bigEndian_mw (acc : AccessType) : ExcNonEl0 MemErrCtx (BigEndian acc) :=
  liftEW (NoUserActions.ArmFull.Functions.BigEndian acc) (bigEndian_ec acc)

private theorem unalignedFaults_mw (acc : AccessDescriptor) (va : BitVec 64) (sz : Int) :
    ExcNonEl0 MemErrCtx (AArch64_UnalignedAccessFaults acc va sz) :=
  liftEW (NoUserActions.ArmFull.Functions.AArch64_UnalignedAccessFaults acc va sz)
    (unalignedFaults_ec acc va sz)

private theorem transRegime_mw (el : BitVec 2) : ExcNonEl0 MemErrCtx (TranslationRegime el) :=
  liftEW (NoUserActions.ArmFull.Functions.TranslationRegime el) (transRegime_ec el)

private theorem impdefBool_mw (s : String) : ExcNonEl0 MemErrCtx (__IMPDEF_boolean s) :=
  liftEW (NoUserActions.ArmFull.Functions.__IMPDEF_boolean s) (impdefBool_ec s)

private theorem haveLSE2_mw (u : Unit) : ExcNonEl0 MemErrCtx (HaveLSE2Ext u) :=
  liftEW (NoUserActions.ArmFull.Functions.HaveLSE2Ext u) (haveLSE2_ec u)

private theorem haveMTE2_mw (u : Unit) : ExcNonEl0 MemErrCtx (HaveMTE2Ext u) :=
  liftEW (NoUserActions.ArmFull.Functions.HaveMTE2Ext u) (haveMTE2_ec u)

private theorem haveLRCPC3_mw (u : Unit) : ExcNonEl0 MemErrCtx (HaveLRCPC3Ext u) :=
  liftEW (NoUserActions.ArmFull.Functions.HaveLRCPC3Ext u) (haveLRCPC3_ec u)

private theorem allInAlignedQty_mw (a : BitVec 64) (sz : Int) (q : Int) :
    ExcNonEl0 MemErrCtx (AllInAlignedQuantity a sz q) :=
  liftEW (NoUserActions.ArmFull.Functions.AllInAlignedQuantity a sz q)
    (allInAlignedQty_ec a sz q)

private theorem constrainBool_mw (u : Unpredictable) :
    ExcNonEl0 MemErrCtx (ConstrainUnpredictableBool u) :=
  liftEW (NoUserActions.ArmFull.Functions.ConstrainUnpredictableBool u) (constrainBool_ec u)

private theorem constrain_mw (u : Unpredictable) :
    ExcNonEl0 MemErrCtx (ConstrainUnpredictable u) :=
  liftEW (NoUserActions.ArmFull.Functions.ConstrainUnpredictable u) (constrain_ec u)

theorem handleExtWriteAbort_errCtx (m : PhysMemRetStatus) (ad : AddressDescriptor)
    (sz : Int) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (HandleExternalWriteAbort m ad sz acc) := by
  unfold HandleExternalWriteAbort
  exc_el [handleExtAbort_errCtx]

theorem memSingleSet1_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (a ispair : Bool) (v : BitVec (sz * 8)) :
    ExcNonEl0 MemErrCtx (AArch64_MemSingle_set__1 va sz acc a ispair v) := by
  unfold AArch64_MemSingle_set__1
  exc_el [bind_haveTME_mw, occLabel_mw, preOccLabel_mw, unknown_bits_mw, translate_errCtx,
    abort_errCtx, accessIsTagChecked_mw, checkTag_errCtx, tagCheckFault_errCtx, speSampleLS_mw,
    physMemWrite_mw, handleExtWriteAbort_errCtx, haveMTE2_mw, haveLSE2_mw, constrainBool_mw,
    alignFault_mw, impdefBool_mw, allInAlignedQty_mw]

theorem memSingleSet_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (a : Bool)
    (v : BitVec (sz * 8)) :
    ExcNonEl0 MemErrCtx (AArch64_MemSingle_set va sz acc a v) := by
  unfold AArch64_MemSingle_set
  exc_el [memSingleSet1_errCtx, bigEndian_mw, occLabel_mw]

theorem memSet2_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (ispair hf : Bool) (v : BitVec (sz * 8)) :
    ExcNonEl0 MemErrCtx (Mem_set__2 va sz acc ispair hf v) := by
  unfold Mem_set__2
  exc_el [memSingleSet_errCtx, memSingleSet1_errCtx, abort_errCtx, alignFault_mw, bigEndian_mw,
    unalignedFaults_mw, haveLSE2_mw, allInAlignedQty_mw, transRegime_mw, impdefBool_mw,
    undef_constraint_mw, constrain_mw, haveLRCPC3_mw, occLabel_mw]

theorem memSet_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (v : BitVec (sz * 8)) :
    ExcNonEl0 MemErrCtx (Mem_set va sz acc v) := by
  unfold Mem_set
  exc_el [memSet2_errCtx]

theorem memSetP_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (v : BitVec (sz * 8)) :
    ExcNonEl0 MemErrCtx (Mem_set__1 va sz acc ispair v) := by
  unfold Mem_set__1
  exc_el [memSet2_errCtx]

end IsaWitness.Std.Mem.MemReadOk
end
