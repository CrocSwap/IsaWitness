/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.MemReadErrTrans
import IsaWitness.ModelIface.Step.Internal.MemReadOk.ErrElTactic

/-!
# `MemReadOk.MemReadErrEl`: `ExcNonEl0 MemErrCtx` for `Mem_read` and `Mem_read__1`

Proves that under `MemErrCtx` (no active TME, `FEAT_TME = false`, not halted, `EDSCR.HDE = 0`,
AArch64), any `Error_ExceptionTaken ()` raised by `Mem_read` or `Mem_read__1` lands at
`t.regs.PSTATE.EL ≠ 0#2`.
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.SuccessFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Exception

namespace IsaWitness.Std.Mem.MemReadOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

/-- Stronger error-path context: `ErrCtx` plus `FEAT_TME = false`, ensuring
`AArch64_MemSingle_read__1` never enters `FailTransaction`. -/
def MemErrCtx (s : State) : Prop :=
  ErrCtx s ∧ featureAt s.regs .FEAT_TME = false

private theorem memErrCtx_of_errCore {s t : State} (h : errCoreProj t = errCoreProj s)
    (hs : MemErrCtx s) : MemErrCtx t := by
  refine ⟨errCtx_of_errCore h hs.1, ?_⟩
  have hfi : t.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.1) h
  unfold featureAt; rw [hfi]; exact hs.2

private abbrev liftE {α : Type} {m : SailM α}
    (hnu : NoUser m) (hpr : Preserves errCoreProj m) : ExcNonEl0 MemErrCtx m :=
  ExcNonEl0.of_noUser_okInv hnu (fun s v t hs hm => memErrCtx_of_errCore (hpr s v t hm) hs)

private theorem takeExc_m (target_el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) :
    ExcNonEl0 MemErrCtx (AArch64_TakeException target_el rec ret off) := by
  intro s hs
  have h1 := takeExc_errCtx target_el rec ret off s hs.1
  cases h : AArch64_TakeException target_el rec ret off s with
  | ok v t => exact (takeExc_noRet target_el rec ret off s v t h).elim
  | error e t => rw [h] at h1; exact h1

private theorem usingAArch32_m_false {s : State} (hs : MemErrCtx s) :
    match UsingAArch32 () s with
    | .ok b t => b = false ∧ MemErrCtx t
    | .error e _ => e ≠ .User (.Error_ExceptionTaken ()) := by
  unfold UsingAArch32 HaveAArch32 HaveAArch64 ArmFull.assert PreSail.assert
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, Register.PSTATE, hs.1.2.2.2, throw, throwThe,
    MonadExceptOf.throw, IsaWitness.Std.Exception.isFeatureImplemented_run]
  cases featureAt s.regs .FEAT_AA32EL0 <;>
    cases h1 : featureAt s.regs .FEAT_AA64EL0 <;>
    cases h2 : featureAt s.regs .FEAT_AA64EL1 <;>
    cases h3 : featureAt s.regs .FEAT_AA64EL2 <;>
    cases h4 : featureAt s.regs .FEAT_AA64EL3 <;>
    simp [h1, h2, h3, h4, IsaWitness.Std.Exception.isFeatureImplemented_run, EStateM.bind,
      EStateM.pure, EStateM.throw, hs]

private theorem bind_usingAArch32_m {β : Type} (f : Bool → SailM β)
    (hf : ExcNonEl0 MemErrCtx (f false)) :
    ExcNonEl0 MemErrCtx (Bind.bind (m := SailM) (UsingAArch32 ()) f) := by
  intro s hs
  change (match EStateM.bind (UsingAArch32 ()) f s with
    | .ok _ t => MemErrCtx t
    | .error e t => e = .User (.Error_ExceptionTaken ()) → t.regs.PSTATE.EL ≠ 0#2)
  rw [EStateM.bind]
  have h := usingAArch32_m_false hs
  cases hU : UsingAArch32 () s with
  | error e t => rw [hU] at h; intro he; exact absurd he h
  | ok b t => rw [hU] at h; rcases h with ⟨rfl, ht⟩; exact hf t ht

private theorem edscrRead_eq (s : State) :
    EDSCR_read () s = .ok (edscrB s.regs) s := by
  unfold EDSCR_read edscrB
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, Register._EDSCR, Register.MDCCSR_EL0]

private theorem haltOnBPWP_m_false {s : State} (hs : MemErrCtx s) :
    match HaltOnBreakpointOrWatchpoint () s with
    | .ok b t => b = false ∧ MemErrCtx t
    | .error e _ => e ≠ .User (.Error_ExceptionTaken ()) := by
  unfold HaltOnBreakpointOrWatchpoint
  simp only [bind, EStateM.bind, pure]
  cases hH : HaltingAllowed () s with
  | error e t =>
    intro he; subst he; exact (NoUserActions.ArmFull.Functions.HaltingAllowed () s _ t hH).elim
  | ok b t =>
    have ht : MemErrCtx t := memErrCtx_of_errCore (haltingAllowed_ec () s b t hH) hs
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ht⟩
    | true =>
      simp only [↓reduceIte, EStateM.bind, edscrRead_eq t, ht.1.2.2.1, EStateM.pure,
        beq_iff_eq, BitVec.reduceEq]
      exact ⟨trivial, ht⟩

private theorem bind_haltOnBPWP_m {β : Type} (f : Bool → SailM β)
    (hf : ExcNonEl0 MemErrCtx (f false)) :
    ExcNonEl0 MemErrCtx (Bind.bind (m := SailM) (HaltOnBreakpointOrWatchpoint ()) f) := by
  intro s hs
  change (match EStateM.bind (HaltOnBreakpointOrWatchpoint ()) f s with
    | .ok _ t => MemErrCtx t
    | .error e t => e = .User (.Error_ExceptionTaken ()) → t.regs.PSTATE.EL ≠ 0#2)
  rw [EStateM.bind]
  have h := haltOnBPWP_m_false hs
  cases hB : HaltOnBreakpointOrWatchpoint () s with
  | error e t => rw [hB] at h; intro he; exact absurd he h
  | ok b t => rw [hB] at h; rcases h with ⟨rfl, ht⟩; exact hf t ht

private theorem bind_haveTME_m {β : Type} (f : Bool → SailM β)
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

private theorem bind_wp_halt_mE {ρ β : Type} (c1 c2 c3 : Bool) (f : Bool → SailME ρ β)
    (hf : ExcNonEl0E MemErrCtx (f false)) :
    ExcNonEl0E MemErrCtx (Bind.bind (m := SailME ρ) ((do
      (pure ((← do
        (pure ((← do
          if (c1 : Bool) then (do (HaltOnBreakpointOrWatchpoint ()))
          else (pure false)) && c2))) && c3))) : SailME ρ Bool) f) := by
  intro s hs
  cases c1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run,
      pure, ExceptT.pure, ExceptT.mk, EStateM.bind, EStateM.pure, Bool.false_and]
    exact hf s hs
  | true =>
    simp only [↓reduceIte, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, pure, ExceptT.pure,
      ExceptT.mk, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map,
      EStateM.bind]
    have h := haltOnBPWP_m_false hs
    cases hB : HaltOnBreakpointOrWatchpoint () s with
    | error e t => rw [hB] at h; intro he; exact absurd he h
    | ok b t =>
      rw [hB] at h; rcases h with ⟨rfl, ht⟩
      simp only [Bool.false_and]
      exact hf t ht

private theorem haltOnBPWP_m (u : Unit) : ExcNonEl0 MemErrCtx (HaltOnBreakpointOrWatchpoint u) := by
  cases u; intro s hs
  have h := haltOnBPWP_m_false hs
  cases hB : HaltOnBreakpointOrWatchpoint () s with
  | ok b t => rw [hB] at h; exact h.2
  | error e t => rw [hB] at h; intro he; exact absurd he h

private theorem writeReg_EDWAR_m (v : BitVec 64) :
    ExcNonEl0 MemErrCtx (PreSail.writeReg Register.EDWAR v : SailM PUnit) := by
  intro s hs
  simp only [PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  exact memErrCtx_of_errCore (by rfl) hs

private theorem take_exception_m (f : Option FaultRecord) :
    ExcNonEl0 MemErrCtx (take_exception f) := by
  intro s hs
  unfold take_exception
  simp only [ConcurrencyInterfaceV1.sail_take_exception, PreSail.sail_take_exception,
    PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  exact hs

private theorem occLabel_m (k : Nat) : ExcNonEl0 MemErrCtx (occLabel k : SailM ChoiceLabel) :=
  fun _ hs => hs

private theorem preOccLabel_m (k : Nat) :
    ExcNonEl0 MemErrCtx (PreSail.occLabel k : SailM ChoiceLabel) :=
  fun _ hs => hs

private theorem unknown_bits_m (n : Nat) :
    ExcNonEl0 MemErrCtx (__UNKNOWN_bits n : SailM (BitVec n)) := by
  intro s hs
  unfold __UNKNOWN_bits undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt
  simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, Functor.map, EStateM.map, get, getThe,
    MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure,
    EStateM.pure]
  exact hs

private theorem unknown_bit_m (u : Unit) : ExcNonEl0 MemErrCtx (__UNKNOWN_bit u) := by
  intro s hs
  unfold __UNKNOWN_bit undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt
  simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, get, getThe, MonadStateOf.get,
    EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure]
  exact hs

private theorem undef_excRec_m (l : ChoiceLabel) :
    ExcNonEl0 MemErrCtx (undefined_ExceptionRecord l ()) := by
  intro s hs
  unfold undefined_ExceptionRecord undefined_Exception undefined_bitvector_at
    PreSail.undefined_bitvector_at PreSail.chooseAt
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact hs

private theorem undef_secState_m (l : ChoiceLabel) :
    ExcNonEl0 MemErrCtx (undefined_SecurityState l ()) := by
  intro s hs
  unfold undefined_SecurityState internal_pick_at PreSail.internal_pick_at PreSail.chooseAt
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact hs

private theorem undef_constraint_m (l : ChoiceLabel) :
    ExcNonEl0 MemErrCtx (undefined_Constraint l ()) := by
  intro s hs
  unfold undefined_Constraint internal_pick_at PreSail.internal_pick_at PreSail.chooseAt
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact hs

-- Lifted MemErrCtx leaves
private theorem abortSyndrome_m (ec : Exception) (f : FaultRecord) (va : BitVec 64)
    (el : BitVec 2) : ExcNonEl0 MemErrCtx (AArch64_AbortSyndrome ec f va el) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_AbortSyndrome ec f va el)
    (abortSyndrome_ec ec f va el)
private theorem routeSError_m (el : BitVec 2) :
    ExcNonEl0 MemErrCtx (AArch64_RouteToSErrorOffset el) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_RouteToSErrorOffset el) (routeSError_ec el)
private theorem syncExtTarget_m (f : FaultRecord) :
    ExcNonEl0 MemErrCtx (AArch64_SyncExternalAbortTarget f) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_SyncExternalAbortTarget f) (syncExtTarget_ec f)
private theorem isExtAbort1_m (f : FaultRecord) : ExcNonEl0 MemErrCtx (IsExternalAbort__1 f) :=
  liftE (NoUserActions.ArmFull.Functions.IsExternalAbort__1 f) (isExtAbort1_ec f)
private theorem isSecondStage_m (f : FaultRecord) : ExcNonEl0 MemErrCtx (IsSecondStage f) :=
  liftE (NoUserActions.ArmFull.Functions.IsSecondStage f) (isSecondStage_ec f)
private theorem reportGPC_m (f : FaultRecord) : ExcNonEl0 MemErrCtx (ReportAsGPCException f) :=
  liftE (NoUserActions.ArmFull.Functions.ReportAsGPCException f) (reportGPC_ec f)
private theorem isDebugExc_m (f : FaultRecord) : ExcNonEl0 MemErrCtx (IsDebugException f) :=
  liftE (NoUserActions.ArmFull.Functions.IsDebugException f) (isDebugExc_ec f)
private theorem reportTCF_m (el : BitVec 2) (el0 : BitVec 1) :
    ExcNonEl0 MemErrCtx (AArch64_ReportTagCheckFault el el0) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_ReportTagCheckFault el el0)
    (reportTCF_ec el el0)
private theorem haveMTEAsym_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveMTEAsymFaultExt u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveMTEAsymFaultExt u) (haveMTEAsym_ec u)
private theorem haveMTEAsync_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveMTEAsyncExt u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveMTEAsyncExt u) (haveMTEAsync_ec u)
private theorem haveAFU_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveAccessFlagUpdateExt u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveAccessFlagUpdateExt u) (haveAFU_ec u)
private theorem haveAtomic_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveAtomicExt u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveAtomicExt u) (haveAtomic_ec u)
private theorem haveDBM_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveDirtyBitModifierExt u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveDirtyBitModifierExt u) (haveDBM_ec u)
private theorem thisInstrAddr_m (n : Nat) : ExcNonEl0 MemErrCtx (ThisInstrAddr n) :=
  liftE (NoUserActions.ArmFull.Functions.ThisInstrAddr n) (thisInstrAddr_ec n)
private theorem el2Enabled_m (u : Unit) : ExcNonEl0 MemErrCtx (EL2Enabled u) :=
  liftE (NoUserActions.ArmFull.Functions.EL2Enabled u) (el2Enabled_ec u)
private theorem haveNV2_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveNV2Ext u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveNV2Ext u) (haveNV2_ec u)
private theorem haveRME_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveRME u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveRME u) (haveRME_ec u)
private theorem haveDF_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveDoubleFaultExt u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveDoubleFaultExt u) (haveDF_ec u)
private theorem haveRAS_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveRASExt u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveRASExt u) (haveRAS_ec u)
private theorem usingAArch32_m (u : Unit) : ExcNonEl0 MemErrCtx (UsingAArch32 u) :=
  liftE (NoUserActions.ArmFull.Functions.UsingAArch32 u) (usingAArch32_ec u)
private theorem noFault1_m (acc : AccessDescriptor) : ExcNonEl0 MemErrCtx (NoFault__1 acc) :=
  liftE (NoUserActions.ArmFull.Functions.NoFault__1 acc) (noFault1_ec acc)
private theorem isExtSync1_m (f : FaultRecord) : ExcNonEl0 MemErrCtx (IsExternalSyncAbort__1 f) :=
  liftE (NoUserActions.ArmFull.Functions.IsExternalSyncAbort__1 f) (isExtSync1_ec f)
private theorem isExtSyncTaken_m (m : PhysMemRetStatus) (w : Bool) (ad : AddressDescriptor)
    (sz : Int) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (IsExternalAbortTakenSynchronously m w ad sz acc) :=
  liftE (NoUserActions.ArmFull.Functions.IsExternalAbortTakenSynchronously m w ad sz acc)
    (isExtSyncTaken_ec m w ad sz acc)
private theorem effectiveTCF_m (el : BitVec 2) : ExcNonEl0 MemErrCtx (AArch64_EffectiveTCF el) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_EffectiveTCF el) (effectiveTCF_ec el)
private theorem genDebugExc_m (u : Unit) :
    ExcNonEl0 MemErrCtx (AArch64_GenerateDebugExceptions u) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_GenerateDebugExceptions u) (genDebugExc_ec u)
private theorem constrainBool_m (u : Unpredictable) :
    ExcNonEl0 MemErrCtx (ConstrainUnpredictableBool u) :=
  liftE (NoUserActions.ArmFull.Functions.ConstrainUnpredictableBool u) (constrainBool_ec u)
private theorem constrain_m (u : Unpredictable) :
    ExcNonEl0 MemErrCtx (ConstrainUnpredictable u) :=
  liftE (NoUserActions.ArmFull.Functions.ConstrainUnpredictable u) (constrain_ec u)
private theorem physMemTagRead_m (ad : AddressDescriptor) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (PhysMemTagRead ad acc) :=
  liftE (NoUserActions.ArmFull.Functions.PhysMemTagRead ad acc) (physMemTagRead_ec ad acc)
private theorem s1TransRegime1_m (u : Unit) : ExcNonEl0 MemErrCtx (S1TranslationRegime__1 u) :=
  liftE (NoUserActions.ArmFull.Functions.S1TranslationRegime__1 u) (s1TransRegime1_ec u)
private theorem ipaValid_m (f : FaultRecord) : ExcNonEl0 MemErrCtx (IPAValid f) :=
  liftE (NoUserActions.ArmFull.Functions.IPAValid f) (ipaValid_ec f)
private theorem elUsingAArch32_m (el : BitVec 2) : ExcNonEl0 MemErrCtx (ELUsingAArch32 el) :=
  liftE (NoUserActions.ArmFull.Functions.ELUsingAArch32 el) (elUsingAArch32_errCore el)
private theorem currSecState_m (u : Unit) : ExcNonEl0 MemErrCtx (CurrentSecurityState u) :=
  liftE (NoUserActions.ArmFull.Functions.CurrentSecurityState u) (currSecState_ec u)
private theorem encodeGPCSC_m (g : GPCFRecord) : ExcNonEl0 MemErrCtx (EncodeGPCSC g) :=
  liftE (NoUserActions.ArmFull.Functions.EncodeGPCSC g) (encodeGPCSC_ec g)
private theorem genDebugExcFrom_m (el : BitVec 2) (ss : SecurityState) (m : BitVec 1) :
    ExcNonEl0 MemErrCtx (AArch64_GenerateDebugExceptionsFrom el ss m) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom el ss m)
    (genDebugExcFrom_ec el ss m)
private theorem haveLRCPC3_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveLRCPC3Ext u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveLRCPC3Ext u) (haveLRCPC3_ec u)
private theorem encodeLDFSC_m (f : Fault) (lvl : Int) : ExcNonEl0 MemErrCtx (EncodeLDFSC f lvl) :=
  liftE (NoUserActions.ArmFull.Functions.EncodeLDFSC f lvl) (encodeLDFSC_ec f lvl)
private theorem accessIsTagChecked_m (va : BitVec 64) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (AArch64_AccessIsTagChecked va acc) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_AccessIsTagChecked va acc)
    (accessIsTagChecked_ec va acc)
private theorem speSampleLS_m (l : Bool) (acc : AccessDescriptor) (ad : AddressDescriptor) :
    ExcNonEl0 MemErrCtx (SPESampleLoadStore l acc ad) :=
  liftE (NoUserActions.ArmFull.Functions.SPESampleLoadStore l acc ad) (speSampleLS_ec l acc ad)
private theorem physMemRead_m (ad : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) : ExcNonEl0 MemErrCtx (PhysMemRead ad sz acc ti) :=
  liftE (NoUserActions.ArmFull.Functions.PhysMemRead ad sz acc ti) (physMemRead_ec ad sz acc ti)
private theorem alignFault_m (acc : AccessDescriptor) : ExcNonEl0 MemErrCtx (AlignmentFault acc) :=
  liftE (NoUserActions.ArmFull.Functions.AlignmentFault acc) (alignFault_ec acc)
private theorem bigEndian_m (acc : AccessType) : ExcNonEl0 MemErrCtx (BigEndian acc) :=
  liftE (NoUserActions.ArmFull.Functions.BigEndian acc) (bigEndian_ec acc)
private theorem unalignedFaults_m (acc : AccessDescriptor) (va : BitVec 64) (sz : Int) :
    ExcNonEl0 MemErrCtx (AArch64_UnalignedAccessFaults acc va sz) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_UnalignedAccessFaults acc va sz)
    (unalignedFaults_ec acc va sz)
private theorem transRegime_m (el : BitVec 2) : ExcNonEl0 MemErrCtx (TranslationRegime el) :=
  liftE (NoUserActions.ArmFull.Functions.TranslationRegime el) (transRegime_ec el)
private theorem getTSI_m (r : Regime) (ss : SecurityState) (acc : AccessDescriptor)
    (va : BitVec 64) (sz : Int) :
    ExcNonEl0 MemErrCtx (AArch64_GetTranslationStartInfo r ss acc va sz) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_GetTranslationStartInfo r ss acc va sz)
    (getTSI_ec r ss acc va sz)
private theorem startTrans_m (i : TranslationStartInfo) :
    ExcNonEl0 MemErrCtx (start_translation i) :=
  liftE (NoUserActions.ArmFull.Functions.start_translation i) (startTrans_ec i)
private theorem endTrans_m (ad : AddressDescriptor) : ExcNonEl0 MemErrCtx (end_translation ad) :=
  liftE (NoUserActions.ArmFull.Functions.end_translation ad) (endTrans_ec ad)
private theorem speStart_m (i : Nat) : ExcNonEl0 MemErrCtx (SPEStartCounter i) :=
  liftE (NoUserActions.ArmFull.Functions.SPEStartCounter i) (speStart_ec i)
private theorem speStop_m (i : Nat) : ExcNonEl0 MemErrCtx (SPEStopCounter i) :=
  liftE (NoUserActions.ArmFull.Functions.SPEStopCounter i) (speStop_ec i)
private theorem impdefBool_m (s : String) : ExcNonEl0 MemErrCtx (__IMPDEF_boolean s) :=
  liftE (NoUserActions.ArmFull.Functions.__IMPDEF_boolean s) (impdefBool_ec s)
private theorem haveLSE2_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveLSE2Ext u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveLSE2Ext u) (haveLSE2_ec u)
private theorem haveMTE2_m (u : Unit) : ExcNonEl0 MemErrCtx (HaveMTE2Ext u) :=
  liftE (NoUserActions.ArmFull.Functions.HaveMTE2Ext u) (haveMTE2_ec u)
private theorem allInAlignedQty_m (a : BitVec 64) (sz : Int) (q : Int) :
    ExcNonEl0 MemErrCtx (AllInAlignedQuantity a sz q) :=
  liftE (NoUserActions.ArmFull.Functions.AllInAlignedQuantity a sz q) (allInAlignedQty_ec a sz q)
private theorem gpc_m (ad : AddressDescriptor) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (GranuleProtectionCheck ad acc) :=
  liftE (NoUserActions.ArmFull.Functions.GranuleProtectionCheck ad acc) (gpc_ec ad acc)
private theorem numBP_m (u : Unit) : ExcNonEl0 MemErrCtx (NumBreakpointsImplemented u) :=
  liftE (NoUserActions.ArmFull.Functions.NumBreakpointsImplemented u) (numBP_ec u)
private theorem numWP_m (u : Unit) : ExcNonEl0 MemErrCtx (NumWatchpointsImplemented u) :=
  liftE (NoUserActions.ArmFull.Functions.NumWatchpointsImplemented u) (numWP_ec u)
private theorem isBPEnabled_m (n : Nat) : ExcNonEl0 MemErrCtx (IsBreakpointEnabled n) :=
  liftE (NoUserActions.ArmFull.Functions.IsBreakpointEnabled n) (isBPEnabled_ec n)
private theorem isWPEnabled_m (n : Nat) : ExcNonEl0 MemErrCtx (IsWatchpointEnabled n) :=
  liftE (NoUserActions.ArmFull.Functions.IsWatchpointEnabled n) (isWPEnabled_ec n)
private theorem bpMatch_m (n : Nat) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    ExcNonEl0 MemErrCtx (AArch64_BreakpointMatch n va acc sz) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_BreakpointMatch n va acc sz)
    (bpMatch_ec n va acc sz)
private theorem wpMatch_m (n : Nat) (va : BitVec 64) (sz : Int) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (AArch64_WatchpointMatch n va sz acc) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_WatchpointMatch n va sz acc)
    (wpMatch_ec n va sz acc)
private theorem fullTranslate_m (va : BitVec 64) (acc : AccessDescriptor) (a : Bool) :
    ExcNonEl0 MemErrCtx (AArch64_FullTranslate va acc a) :=
  liftE (NoUserActions.ArmFull.Functions.AArch64_FullTranslate va acc a)
    (fullTranslate_ec va acc a)

-- 1. Exception wrappers (all go through takeExc_m!)
theorem dataAbort_errCtx (va : BitVec 64) (f : FaultRecord) :
    ExcNonEl0 MemErrCtx (AArch64_DataAbort va f) := by
  unfold AArch64_DataAbort
  exc_el [takeExc_m, take_exception_m, undef_excRec_m, occLabel_m, preOccLabel_m, unknown_bits_m,
    abortSyndrome_m,
    routeSError_m, syncExtTarget_m, isExtAbort1_m, isSecondStage_m, el2Enabled_m, haveNV2_m,
    haveRME_m, thisInstrAddr_m]

theorem instrAbort_errCtx (va : BitVec 64) (f : FaultRecord) :
    ExcNonEl0 MemErrCtx (AArch64_InstructionAbort va f) := by
  unfold AArch64_InstructionAbort
  exc_el [takeExc_m, take_exception_m, undef_excRec_m, occLabel_m, preOccLabel_m, unknown_bits_m,
    abortSyndrome_m,
    routeSError_m, syncExtTarget_m, isExtAbort1_m, isSecondStage_m, el2Enabled_m, haveDF_m,
    haveRME_m, thisInstrAddr_m]

theorem bpExc_errCtx (f : FaultRecord) :
    ExcNonEl0 MemErrCtx (AArch64_BreakpointException f) := by
  unfold AArch64_BreakpointException
  exc_el [takeExc_m, take_exception_m, undef_excRec_m, occLabel_m, preOccLabel_m, unknown_bits_m,
    abortSyndrome_m, el2Enabled_m,
    thisInstrAddr_m]

theorem wpExc_errCtx (va : BitVec 64) (f : FaultRecord) :
    ExcNonEl0 MemErrCtx (AArch64_WatchpointException va f) := by
  unfold AArch64_WatchpointException
  exc_el [takeExc_m, take_exception_m, undef_excRec_m, occLabel_m, preOccLabel_m, unknown_bits_m,
    abortSyndrome_m, el2Enabled_m,
    haveNV2_m, thisInstrAddr_m]

theorem vcExc_errCtx (f : FaultRecord) :
    ExcNonEl0 MemErrCtx (AArch64_VectorCatchException f) := by
  unfold AArch64_VectorCatchException
  exc_el [takeExc_m, take_exception_m, undef_excRec_m, occLabel_m, preOccLabel_m, unknown_bits_m,
    abortSyndrome_m, el2Enabled_m,
    thisInstrAddr_m]

theorem raiseTCF_errCtx (va : BitVec 64) (f : FaultRecord) :
    ExcNonEl0 MemErrCtx (AArch64_RaiseTagCheckFault va f) := by
  unfold AArch64_RaiseTagCheckFault
  exc_el [takeExc_m, take_exception_m, undef_excRec_m, occLabel_m, preOccLabel_m, unknown_bits_m,
    abortSyndrome_m, el2Enabled_m,
    thisInstrAddr_m]

theorem takeGPC_errCtx (va : BitVec 64) (f : FaultRecord) :
    ExcNonEl0 MemErrCtx (TakeGPCException va f) := by
  unfold TakeGPCException
  exc_el [takeExc_m, take_exception_m, undef_excRec_m, occLabel_m, preOccLabel_m, unknown_bits_m,
    ipaValid_m, encodeGPCSC_m,
    encodeLDFSC_m, unknown_bit_m, routeSError_m, isExtAbort1_m, haveAFU_m, haveAtomic_m,
    haveDBM_m, haveDF_m, haveNV2_m, haveRME_m, thisInstrAddr_m]

theorem abort_errCtx (va : BitVec 64) (f : FaultRecord) :
    ExcNonEl0 MemErrCtx (AArch64_Abort va f) := by
  unfold AArch64_Abort
  exc_el [dataAbort_errCtx, instrAbort_errCtx, bpExc_errCtx, wpExc_errCtx, vcExc_errCtx,
    takeGPC_errCtx, isDebugExc_m, reportGPC_m, usingAArch32_m]

theorem tagCheckFault_errCtx (va : BitVec 64) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (AArch64_TagCheckFault va acc) := by
  unfold AArch64_TagCheckFault
  refine ExcNonEl0.bind_exc (effectiveTCF_m acc.el) (fun tcf =>
    ExcNonEl0.bind_exc (noFault1_m acc) (fun fault => ?_))
  by_cases h0 : tcf = 0#2
  · subst h0; simp only; exact ExcNonEl0.pure_exc _ _
  · by_cases h1 : tcf = 1#2
    · subst h1; simp only; exact raiseTCF_errCtx va _
    · by_cases h2 : tcf = 2#2
      · subst h2; simp only
        exc_el [haveMTEAsync_m, reportTCF_m]
      · have h3 : tcf = 3#2 := by
          revert tcf h0 h1 h2; decide
        subst h3
        change ExcNonEl0 MemErrCtx (do
          let w__1 ← HaveMTEAsymFaultExt ()
          if w__1 = true then
            if acc.read = true then
              AArch64_RaiseTagCheckFault va { fault with statuscode := Fault.Fault_TagCheck }
            else
              let b := BitVec.setWidth 1 (BitVec.join1 [BitVec.access va 55])
              AArch64_ReportTagCheckFault acc.el b
          else pure ())
        exc_el [haveMTEAsym_m, raiseTCF_errCtx, reportTCF_m]

theorem handleExtAbort_errCtx (m : PhysMemRetStatus) (w : Bool) (ad : AddressDescriptor)
    (sz : Int) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (HandleExternalAbort m w ad sz acc) := by
  unfold HandleExternalAbort
  exc_el [bind_usingAArch32_m, abort_errCtx, haveRAS_m, isExtSync1_m, isExtSyncTaken_m,
    noFault1_m]

theorem handleExtReadAbort_errCtx (m : PhysMemRetStatus) (ad : AddressDescriptor)
    (sz : Int) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (HandleExternalReadAbort m ad sz acc) := by
  unfold HandleExternalReadAbort
  exc_el [handleExtAbort_errCtx]

theorem allocTagCheck_errCtx (ad : AddressDescriptor) (acc : AccessDescriptor) (ptag : BitVec 4) :
    ExcNonEl0 MemErrCtx (AArch64_AllocationTagCheck ad acc ptag) := by
  unfold AArch64_AllocationTagCheck
  exc_el [occLabel_m, preOccLabel_m, unknown_bits_m, physMemTagRead_m, handleExtReadAbort_errCtx]

theorem checkTag_errCtx (ad : AddressDescriptor) (acc : AccessDescriptor) (ptag : BitVec 4) :
    ExcNonEl0 MemErrCtx (AArch64_CheckTag ad acc ptag) := by
  unfold AArch64_CheckTag
  exc_el [allocTagCheck_errCtx]

-- 2. Debug check chain (Halt skipped via bind_haltOnBPWP_m / bind_wp_halt_mE)
theorem checkBP_errCtx (f : FaultRecord) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    ExcNonEl0 MemErrCtx (AArch64_CheckBreakpoint f va acc sz) := by
  unfold AArch64_CheckBreakpoint
  exc_el [bind_haltOnBPWP_m, haltOnBPWP_m, occLabel_m, preOccLabel_m, unknown_bits_m,
    s1TransRegime1_m, elUsingAArch32_m,
    noFault1_m, numBP_m, isBPEnabled_m, bpMatch_m, genDebugExc_m, usingAArch32_m,
    constrainBool_m, constrain_m]

theorem checkWP_errCtx (f : FaultRecord) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    ExcNonEl0 MemErrCtx (AArch64_CheckWatchpoint f va acc sz) := by
  unfold AArch64_CheckWatchpoint
  exc_el [bind_wp_halt_mE, bind_haltOnBPWP_m, haltOnBPWP_m, occLabel_m, preOccLabel_m,
    unknown_bits_m, s1TransRegime1_m,
    elUsingAArch32_m, writeReg_EDWAR_m, noFault1_m, numWP_m, isWPEnabled_m, wpMatch_m,
    genDebugExc_m, usingAArch32_m, constrainBool_m, constrain_m]

theorem checkDebug_errCtx (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    ExcNonEl0 MemErrCtx (AArch64_CheckDebug va acc sz) := by
  unfold AArch64_CheckDebug
  exc_el [haltOnBPWP_m (), occLabel_m, preOccLabel_m, unknown_bits_m, undef_secState_m,
    currSecState_m, genDebugExcFrom_m,
    checkBP_errCtx, checkWP_errCtx, genDebugExc_m, noFault1_m]

-- 3. Translation and memory read chain
theorem translate_errCtx (va : BitVec 64) (acc : AccessDescriptor) (a : Bool) (sz : Int) :
    ExcNonEl0 MemErrCtx (AArch64_TranslateAddress va acc a sz) := by
  unfold AArch64_TranslateAddress
  exc_el [undef_secState_m, occLabel_m, preOccLabel_m, unknown_bits_m, transRegime_m, getTSI_m,
    startTrans_m, endTrans_m,
    fullTranslate_m, checkDebug_errCtx, speStart_m, speStop_m, gpc_m, haveRME_m, impdefBool_m]

theorem memSingleRead1_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (a : Bool) (ispair : Bool) :
    ExcNonEl0 MemErrCtx (AArch64_MemSingle_read__1 va sz acc a ispair) := by
  unfold AArch64_MemSingle_read__1
  exc_el [bind_haveTME_m, occLabel_m, preOccLabel_m, unknown_bits_m, translate_errCtx,
    abort_errCtx, accessIsTagChecked_m,
    checkTag_errCtx, tagCheckFault_errCtx, speSampleLS_m, physMemRead_m,
    handleExtReadAbort_errCtx, haveMTE2_m, haveLSE2_m, constrainBool_m, alignFault_m,
    impdefBool_m, allInAlignedQty_m]

theorem memSingleRead_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (a : Bool) :
    ExcNonEl0 MemErrCtx (AArch64_MemSingle_read va sz acc a) := by
  unfold AArch64_MemSingle_read
  exc_el [memSingleRead1_errCtx, bigEndian_m, occLabel_m]

theorem memRead2_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (ispair : Bool) (hf : Bool) :
    ExcNonEl0 MemErrCtx (Mem_read__2 va sz acc ispair hf) := by
  unfold Mem_read__2
  exc_el [memSingleRead_errCtx, memSingleRead1_errCtx, abort_errCtx, alignFault_m, bigEndian_m,
    unalignedFaults_m, haveLSE2_m, allInAlignedQty_m, transRegime_m, impdefBool_m,
    undef_constraint_m, constrain_m, haveLRCPC3_m, occLabel_m]

theorem memRead_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) :
    ExcNonEl0 MemErrCtx (Mem_read va sz acc) := by
  unfold Mem_read
  exc_el [memRead2_errCtx]

theorem memReadP_errCtx (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool) :
    ExcNonEl0 MemErrCtx (Mem_read__1 va sz acc ispair) := by
  unfold Mem_read__1
  exc_el [memRead2_errCtx]

end IsaWitness.Std.Mem.MemReadOk
