/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.TakeExcProofB
import IsaWitness.ModelIface.Step.Internal.MemReadOk.ErrElTactic

/-!
# `MemReadOk.TakeExcMain`: `Halt__1`, `CheckExceptionCatch`, and `AArch64_TakeException`
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
include hMF hSF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.SuccessFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk

namespace IsaWitness.Std.Mem.MemReadOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

omit hMF hSF in
theorem skip_tme_bind {P : State → Prop} {α : Type} (hP : ∀ s, P s → TmeOk s)
    (f : Bool → SailM α) (hf : ExcNonEl0 P (f false)) :
    ExcNonEl0 P (EStateM.bind (do
      if ((← do HaveTME ()) : Bool) then
        (do let w ← ((do readReg Register.TSTATE) : SailM TMState)
            pure ((w.depth >b 0) : Bool))
      else pure false) f) := by
  intro s hs
  have h := haveTme_depth_false (hP s hs)
  simp only [EStateM.bind, h]
  exact hf s hs

omit hMF hSF in
theorem bind_pstate_upd_postEl {β : Type} (upd : ProcState → ProcState)
    (hEL : ∀ p, (upd p).EL = p.EL) (f : PUnit → SailM β) (hf : ExcNonEl0 PostEl (f ())) :
    ExcNonEl0 PostEl (EStateM.bind (readReg Register.PSTATE) fun w =>
      EStateM.bind (writeReg Register.PSTATE (upd w)) f) := by
  intro s ⟨hel, htme⟩
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, writeReg, PreSail.writeReg, get, getThe,
    MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, Register.PSTATE]
  exact hf _ ⟨by rw [hEL]; exact hel, htme⟩

omit hMF hSF in
omit hMF hSF in
theorem writeReg_edesr_postEl (v : BitVec 32) :
    ExcNonEl0 PostEl (writeReg Register.EDESR v : SailM PUnit) :=
  writeReg_other_postEl Register.EDESR v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit hMF hSF in
theorem writeReg_dlr_postEl (v : BitVec 64) :
    ExcNonEl0 PostEl (writeReg Register.DLR_EL0 v : SailM PUnit) :=
  writeReg_other_postEl Register.DLR_EL0 v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit hMF hSF in
theorem writeReg_dspsr_postEl (v : BitVec 64) :
    ExcNonEl0 PostEl (writeReg Register.DSPSR_EL0 v : SailM PUnit) :=
  writeReg_other_postEl Register.DSPSR_EL0 v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit hMF hSF in
theorem writeReg_pstate_tme (v : ProcState) :
    ExcNonEl0 TmeOk (writeReg Register.PSTATE v : SailM PUnit) :=
  writeReg_other_tme Register.PSTATE v (fun _ => rfl) (fun _ => rfl)

omit hMF hSF in
theorem writeReg_btypeNext_postEl (v : BitVec 2) :
    ExcNonEl0 PostEl (writeReg Register.BTypeNext v : SailM PUnit) :=
  writeReg_other_postEl Register.BTypeNext v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit hMF hSF in
theorem writeReg_btypeTaken_postEl (v : BranchType) :
    ExcNonEl0 PostEl (writeReg Register.Branchtypetaken v : SailM PUnit) :=
  writeReg_other_postEl Register.Branchtypetaken v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit hMF hSF in
theorem writeReg_branchTaken_postEl (v : Bool) :
    ExcNonEl0 PostEl (writeReg Register.__BranchTaken v : SailM PUnit) :=
  writeReg_other_postEl Register.__BranchTaken v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit hMF hSF in
theorem writeReg_shouldSS_postEl (v : Bool) :
    ExcNonEl0 PostEl (writeReg Register.ShouldAdvanceSS v : SailM PUnit) :=
  writeReg_other_postEl Register.ShouldAdvanceSS v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit hMF hSF in
theorem writeReg_shouldIT_postEl (v : Bool) :
    ExcNonEl0 PostEl (writeReg Register.ShouldAdvanceIT v : SailM PUnit) :=
  writeReg_other_postEl Register.ShouldAdvanceIT v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private theorem getPSR_postEl (st : ExceptionalOccurrenceTargetState) (w : Nat) :
    ExcNonEl0 PostEl (GetPSRFromPSTATE st w) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.GetPSRFromPSTATE st w)
    (okInv_postEl_of_preserves (getPSR_elTme st w))
private theorem usingAArch32_postEl (u : Unit) : ExcNonEl0 PostEl (UsingAArch32 u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.UsingAArch32 u)
    (okInv_postEl_of_preserves (usingAArch32_elTme u))
private theorem haveEL_postEl (el : BitVec 2) : ExcNonEl0 PostEl (HaveEL el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveEL el)
    (okInv_postEl_of_preserves (haveEL_elTme el))
private theorem elUsingAArch32_postEl (el : BitVec 2) : ExcNonEl0 PostEl (ELUsingAArch32 el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ELUsingAArch32 el)
    (okInv_postEl_of_preserves (elUsingAArch32_elTme el))
private theorem edscrWrite_postEl (v : BitVec 32) : ExcNonEl0 PostEl (EDSCR_write v) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.EDSCR_write v)
    (okInv_postEl_of_preserves (edscrWrite_elTme v))
private theorem edscrRead_postEl (u : Unit) : ExcNonEl0 PostEl (EDSCR_read u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.EDSCR_read u)
    (okInv_postEl_of_preserves (edscrRead_elTme u))
private theorem dlrWrite_postEl (v : BitVec 32) : ExcNonEl0 PostEl (DLR_write v) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.DLR_write v)
    (okInv_postEl_of_preserves (dlrWrite_elTme v))
private theorem dspsrWrite_postEl (v : BitVec 32) : ExcNonEl0 PostEl (DSPSR_write v) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.DSPSR_write v)
    (okInv_postEl_of_preserves (dspsrWrite_elTme v))
private theorem dspsr2Write_postEl (v : BitVec 32) : ExcNonEl0 PostEl (DSPSR2_write v) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.DSPSR2_write v)
    (okInv_postEl_of_preserves (dspsr2Write_elTme v))
private theorem updateEdscr_postEl (u : Unit) : ExcNonEl0 PostEl (UpdateEDSCRFields u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.UpdateEDSCRFields u)
    (okInv_postEl_of_preserves (updateEdscr_elTme u))
private theorem haltingAllowed_postEl (u : Unit) : ExcNonEl0 PostEl (HaltingAllowed u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaltingAllowed u)
    (okInv_postEl_of_preserves (haltingAllowed_elTme u))
private theorem curSecState_postEl (u : Unit) : ExcNonEl0 PostEl (CurrentSecurityState u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.CurrentSecurityState u)
    (okInv_postEl_of_preserves (curSecState_elTme u))
private theorem haveMTE_postEl (u : Unit) : ExcNonEl0 PostEl (HaveMTEExt u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveMTEExt u)
    (okInv_postEl_of_preserves (haveMTE_elTme u))
private theorem haveBTI_tmeE (u : Unit) : ExcNonEl0 TmeOk (HaveBTIExt u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveBTIExt u)
    (fun s a t htme hm => by
      have heq := haveBTI_elTme u s a t hm
      have h1 : t.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.2.1) heq
      have h2 : t.regs.TSTATE = s.regs.TSTATE := congrArg (fun p => p.2.2) heq
      rcases htme with hno | hz
      · exact .inl (by unfold featureAt at hno ⊢; rw [h1]; exact hno)
      · exact .inr (by rw [h2]; exact hz))
private theorem haveBTI_postEl (u : Unit) : ExcNonEl0 PostEl (HaveBTIExt u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveBTIExt u)
    (okInv_postEl_of_preserves (haveBTI_elTme u))
private theorem haveSSBS_postEl (u : Unit) : ExcNonEl0 PostEl (HaveSSBSExt u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveSSBSExt u)
    (okInv_postEl_of_preserves (haveSSBS_elTme u))
private theorem haveFeatNMI_postEl (u : Unit) : ExcNonEl0 PostEl (HaveFeatNMI u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveFeatNMI u)
    (okInv_postEl_of_preserves (haveFeatNMI_elTme u))
private theorem sctlrRead1_postEl (u : Unit) : ExcNonEl0 PostEl (SCTLR_read__1 u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.SCTLR_read__1 u)
    (okInv_postEl_of_preserves (sctlrRead1_elTme u))
private theorem havePAN_postEl (u : Unit) : ExcNonEl0 PostEl (HavePANExt u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HavePANExt u)
    (okInv_postEl_of_preserves (havePAN_elTme u))
private theorem elIsInHost_postEl (el : BitVec 2) : ExcNonEl0 PostEl (ELIsInHost el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ELIsInHost el)
    (okInv_postEl_of_preserves (elIsInHost_elTme el))
private theorem haveUAO_postEl (u : Unit) : ExcNonEl0 PostEl (HaveUAOExt u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveUAOExt u)
    (okInv_postEl_of_preserves (haveUAO_elTme u))
private theorem elrSet1_postEl (v : BitVec 64) : ExcNonEl0 PostEl (ELR_set__1 v) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ELR_set__1 v)
    (okInv_postEl_of_preserves (elrSet1_elTme v))
private theorem spsrSet_postEl (v : BitVec 64) : ExcNonEl0 PostEl (SPSR_set v) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.SPSR_set v)
    (okInv_postEl_of_preserves (spsrSet_elTme v))
private theorem vbarRead1_postEl (u : Unit) : ExcNonEl0 PostEl (VBAR_read__1 u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.VBAR_read__1 u)
    (okInv_postEl_of_preserves (vbarRead1_elTme u))
private theorem branchTo_postEl (t : BitVec 64) (bt : BranchType) (b : Bool) :
    ExcNonEl0 PostEl (BranchTo t bt b) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.BranchTo t bt b)
    (okInv_postEl_of_preserves (branchTo_elTme t bt b))
private theorem takeUnmasked_postEl (b : Bool) :
    ExcNonEl0 PostEl (TakeUnmaskedPhysicalSErrorInterrupts b) :=
  ExcNonEl0.of_notExcTaken_okInv (takeUnmasked_notExcTaken b)
    (okInv_postEl_of_preserves (takeUnmasked_elTme b))

private theorem thisInstrAddr_postEl (n : Nat) : ExcNonEl0 PostEl (ThisInstrAddr n) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ThisInstrAddr n)
    (okInv_postEl_of_preserves (thisInstrAddr_elTme n))
private theorem haveRME_postEl (u : Unit) : ExcNonEl0 PostEl (HaveRME u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveRME u)
    (okInv_postEl_of_preserves (haveRME_elTme u))
private theorem havev8p9Debug_postEl (u : Unit) : ExcNonEl0 PostEl (Havev8p9Debug u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.Havev8p9Debug u)
    (okInv_postEl_of_preserves (havev8p9Debug_elTme u))
private theorem extRootDebug_postEl (u : Unit) :
    ExcNonEl0 PostEl (ExternalRootInvasiveDebugEnabled u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ExternalRootInvasiveDebugEnabled u)
    (okInv_postEl_of_preserves (extRootDebug_elTme u))
private theorem extSecDebug_postEl (u : Unit) :
    ExcNonEl0 PostEl (ExternalSecureInvasiveDebugEnabled u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled u)
    (okInv_postEl_of_preserves (extSecDebug_elTme u))
private theorem constrainBool_postEl (c : Unpredictable) :
    ExcNonEl0 PostEl (ConstrainUnpredictableBool c) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ConstrainUnpredictableBool c)
    (okInv_postEl_of_preserves (constrainBool_elTme c))
private theorem edeccrRead_postEl (u : Unit) : ExcNonEl0 PostEl (EDECCR_read u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.EDECCR_read u)
    (okInv_postEl_of_preserves (edeccrRead_elTme u))
private theorem haveExtEC_postEl (u : Unit) : ExcNonEl0 PostEl (HaveExtendedECDebugEvents u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveExtendedECDebugEvents u)
    (okInv_postEl_of_preserves (haveExtEC_elTme u))
private theorem havev8p8Debug_postEl (u : Unit) : ExcNonEl0 PostEl (Havev8p8Debug u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.Havev8p8Debug u)
    (okInv_postEl_of_preserves (havev8p8Debug_elTme u))
private theorem secStateAtEL_postEl (el : BitVec 2) : ExcNonEl0 PostEl (SecurityStateAtEL el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.SecurityStateAtEL el)
    (okInv_postEl_of_preserves (secStateAtEL_elTme el))

theorem halt1_postEl (reason : BitVec 6) (rec : Bool) : ExcNonEl0 PostEl (Halt__1 reason rec) := by
  unfold Halt__1
  refine skip_tme_bind (fun (_ : State) (h : PostEl _) => h.2) _ ?_
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  exc_el [getPSR_postEl, usingAArch32_postEl, haveEL_postEl, elUsingAArch32_postEl,
    edscrWrite_postEl, edscrRead_postEl, dlrWrite_postEl, dspsrWrite_postEl, dspsr2Write_postEl,
    updateEdscr_postEl, haltingAllowed_postEl, curSecState_postEl,
    haveMTE_postEl, haveBTI_postEl, haveSSBS_postEl,
    thisInstrAddr_postEl, haveRME_postEl, havev8p9Debug_postEl, extRootDebug_postEl,
    extSecDebug_postEl, constrainBool_postEl, writeReg_dlr_postEl, writeReg_dspsr_postEl,
    endOfInstr_postEl]

theorem halt_postEl (reason : BitVec 6) : ExcNonEl0 PostEl (Halt reason) := by
  unfold Halt
  exact halt1_postEl reason false

theorem checkExcCatch_postEl (enter : Bool) : ExcNonEl0 PostEl (CheckExceptionCatch enter) := by
  unfold CheckExceptionCatch
  exc_el [haltingAllowed_postEl, curSecState_postEl, edscrRead_postEl, haveEL_postEl,
    elUsingAArch32_postEl, edeccrRead_postEl, haveExtEC_postEl, havev8p8Debug_postEl,
    secStateAtEL_postEl, writeReg_edesr_postEl, halt_postEl]

-- Pre-EL `ExcNonEl0 TmeOk` leaves for `AArch64_TakeException`.
private theorem haveEL_tmeE (el : BitVec 2) : ExcNonEl0 TmeOk (HaveEL el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveEL el)
    (okInv_tmeOk_of_preserves (haveEL_tme el))
private theorem elUsingAArch32_tmeE (el : BitVec 2) : ExcNonEl0 TmeOk (ELUsingAArch32 el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ELUsingAArch32 el)
    (okInv_tmeOk_of_preserves (elUsingAArch32_tme el))
private theorem usingAArch32_tmeE (u : Unit) : ExcNonEl0 TmeOk (UsingAArch32 u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.UsingAArch32 u)
    (okInv_tmeOk_of_preserves (usingAArch32_tme u))
private theorem haveIESB_tmeE (u : Unit) : ExcNonEl0 TmeOk (HaveIESB u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveIESB u)
    (okInv_tmeOk_of_preserves (haveIESB_tme u))
private theorem sctlrRead_tmeE (el : BitVec 2) : ExcNonEl0 TmeOk (SCTLR_read el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.SCTLR_read el)
    (okInv_tmeOk_of_preserves (sctlrRead_tme el))
private theorem haveDoubleFault_tmeE (u : Unit) : ExcNonEl0 TmeOk (HaveDoubleFaultExt u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveDoubleFaultExt u)
    (okInv_tmeOk_of_preserves (haveDoubleFault_tme u))
private theorem insertIESB_tmeE (el : BitVec 2) :
    ExcNonEl0 TmeOk (InsertIESBBeforeException el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.InsertIESBBeforeException el)
    (okInv_tmeOk_of_preserves (insertIESB_tme el))
private theorem takeUnmasked_tmeE (b : Bool) :
    ExcNonEl0 TmeOk (TakeUnmaskedPhysicalSErrorInterrupts b) :=
  ExcNonEl0.of_notExcTaken_okInv (takeUnmasked_notExcTaken b)
    (okInv_tmeOk_of_preserves (takeUnmasked_tme b))
private theorem haveBRB_tmeE (u : Unit) : ExcNonEl0 TmeOk (HaveBRBExt u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveBRBExt u)
    (okInv_tmeOk_of_preserves (haveBRB_tme u))
private theorem brbeExc_tmeE (rec : ExceptionRecord) (per ta : BitVec 64) (el : BitVec 2)
    (ts : Bool) : ExcNonEl0 TmeOk (BRBEException rec per ta el ts) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.BRBEException rec per ta el ts)
    (okInv_tmeOk_of_preserves (brbeExc_tme rec per ta el ts))
private theorem haveSME_tmeE (u : Unit) : ExcNonEl0 TmeOk (HaveSME u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveSME u)
    (okInv_tmeOk_of_preserves (haveSME_tme u))
private theorem maybeZeroSVE_tmeE (el : BitVec 2) : ExcNonEl0 TmeOk (MaybeZeroSVEUppers el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.MaybeZeroSVEUppers el)
    (okInv_tmeOk_of_preserves (maybeZeroSVE_tme el))
private theorem maybeZeroReg_tmeE (u : Unit) :
    ExcNonEl0 TmeOk (AArch64_MaybeZeroRegisterUppers u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.AArch64_MaybeZeroRegisterUppers u)
    (okInv_tmeOk_of_preserves (maybeZeroReg_tme u))
private theorem resetSVE_tmeE (u : Unit) : ExcNonEl0 TmeOk (ResetSVEState u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ResetSVEState u)
    (okInv_tmeOk_of_preserves (resetSVE_tme u))
private theorem getPSR_tmeE (st : ExceptionalOccurrenceTargetState) (w : Nat) :
    ExcNonEl0 TmeOk (GetPSRFromPSTATE st w) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.GetPSRFromPSTATE st w)
    (okInv_tmeOk_of_preserves (getPSR_tme st w))
private theorem el2Enabled_tmeE (u : Unit) : ExcNonEl0 TmeOk (EL2Enabled u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.EL2Enabled u)
    (okInv_tmeOk_of_preserves (el2Enabled_tme u))
private theorem isInHost_tmeE (u : Unit) : ExcNonEl0 TmeOk (IsInHost u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.IsInHost u)
    (okInv_tmeOk_of_preserves (isInHost_tme u))
private theorem haveNV_tmeE (u : Unit) : ExcNonEl0 TmeOk (HaveNVExt u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveNVExt u)
    (okInv_tmeOk_of_preserves (haveNV_tme u))
private theorem haveNV2_tmeE (u : Unit) : ExcNonEl0 TmeOk (HaveNV2Ext u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveNV2Ext u)
    (okInv_tmeOk_of_preserves (haveNV2_tme u))
private theorem haveGCS_tmeE (u : Unit) : ExcNonEl0 TmeOk (HaveGCS u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveGCS u)
    (okInv_tmeOk_of_preserves (haveGCS_tme u))
private theorem getEXLOCKEN_tmeE (u : Unit) : ExcNonEl0 TmeOk (GetCurrentEXLOCKEN u) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.GetCurrentEXLOCKEN u)
    (okInv_tmeOk_of_preserves (getEXLOCKEN_tme u))
private theorem reportExc_tmeE (rec : ExceptionRecord) (el : BitVec 2) :
    ExcNonEl0 TmeOk (AArch64_ReportException rec el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.AArch64_ReportException rec el)
    (okInv_tmeOk_of_preserves (reportExc_tme rec el))
private theorem vbarRead_tmeE (el : BitVec 2) : ExcNonEl0 TmeOk (VBAR_read el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.VBAR_read el)
    (okInv_tmeOk_of_preserves (vbarRead_tme el))
private theorem constrainBool_tmeE (c : Unpredictable) :
    ExcNonEl0 TmeOk (ConstrainUnpredictableBool c) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ConstrainUnpredictableBool c)
    (okInv_tmeOk_of_preserves (constrainBool_tme c))
private theorem elrSet1_tmeE (v : BitVec 64) : ExcNonEl0 TmeOk (ELR_set__1 v) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ELR_set__1 v)
    (fun s u t hs h => okInv_tmeOk_of_preserves
      (fun a r b hr => congrArg Prod.snd (elrSet1_elTme v a r b hr)) s u t hs h)
private theorem spsrSet_tmeE (v : BitVec 64) : ExcNonEl0 TmeOk (SPSR_set v) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.SPSR_set v)
    (fun s u t hs h => okInv_tmeOk_of_preserves
      (fun a r b hr => congrArg Prod.snd (spsrSet_elTme v a r b hr)) s u t hs h)
private theorem secStateAtEL_tmeE (el : BitVec 2) : ExcNonEl0 TmeOk (SecurityStateAtEL el) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.SecurityStateAtEL el)
    (fun s u t hs h => okInv_tmeOk_of_preserves
      (fun a r b hr => congrArg Prod.snd (secStateAtEL_elTme el a r b hr)) s u t hs h)
private theorem branchTo_tmeE (t : BitVec 64) (bt : BranchType) (b : Bool) :
    ExcNonEl0 TmeOk (BranchTo t bt b) :=
  ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.BranchTo t bt b)
    (fun s u t' hs h => okInv_tmeOk_of_preserves
      (fun a r b' hr => congrArg Prod.snd (branchTo_elTme t bt b a r b' hr)) s u t' hs h)

omit hMF hSF in
private def ExcErrOnly {α : Type} (P : State → Prop) (m : SailM α) : Prop :=
  ∀ s e t, P s → m s = .error e t → e = .User (.Error_ExceptionTaken ()) → t.regs.PSTATE.EL ≠ 0#2

omit hMF hSF in
private theorem excErrOnly_bind {α β : Type} {P : State → Prop} {m : SailM α} {f : α → SailM β}
    (hm : ExcNonEl0 P m) (hf : ∀ a, ExcErrOnly P (f a)) : ExcErrOnly P (EStateM.bind m f) := by
  intro s e t hs h he
  have h1 := hm s hs
  simp only [EStateM.bind] at h
  cases hx : m s with
  | error e' u => rw [hx] at h h1; cases h; exact h1 he
  | ok a u => rw [hx] at h h1; exact hf a u e t h1 h he

omit hMF hSF in
private theorem excErrOnly_of_exc {α : Type} {P : State → Prop} {m : SailM α}
    (hm : ExcNonEl0 P m) : ExcErrOnly P m := by
  intro s e t hs h he
  have h1 := hm s hs; rw [h] at h1; exact h1 he

omit hMF in
private theorem excErrOnly_skip_halted {α : Type} (f : Bool → SailM α)
    (hf : ExcNonEl0 TmeOk (f false)) : ExcErrOnly ErrCtx (EStateM.bind (Halted ()) f) := by
  intro s e t hs h he
  have hH := hSF.Arch_ArchFacts_Exception_Internal_Run_Facts.halted_run s
  simp only [EStateM.bind, hH, hs.2.1] at h
  exact excErrOnly_of_exc hf s e t hs.1 h he

/-- Core error-path EL theorem for `AArch64_TakeException`: under `ErrCtx`, any
`Error_ExceptionTaken ()` lands at `PSTATE.EL ≠ 0#2`. -/

private theorem allint_upd_postEl :
    ExcNonEl0 PostEl (do
      let w__72 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      let w__73 ← (( do (SCTLR_read__1 ()) ) : SailM (BitVec 64) )
      writeReg Register.PSTATE { w__72 with ALLINT := (Complement.complement
          (_get_SCTLRType_SPINTMASK w__73)) }) := by
  exact ExcNonEl0.bind_pstate_mid_upd_postEl (SCTLR_read__1 ())
    (NoUserActions.ArmFull.Functions.SCTLR_read__1 ()) (sctlrRead1_elTme ())
    (fun w a => { w with ALLINT := Complement.complement (_get_SCTLRType_SPINTMASK a) })
    (fun _ _ => rfl)

private theorem ssbs_upd_postEl :
    ExcNonEl0 PostEl (do
      let w__96 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      let w__97 ← (( do (SCTLR_read__1 ()) ) : SailM (BitVec 64) )
      writeReg Register.PSTATE { w__96 with SSBS := (_get_SCTLRType_DSSBS w__97) }) := by
  exact ExcNonEl0.bind_pstate_mid_upd_postEl (SCTLR_read__1 ())
    (NoUserActions.ArmFull.Functions.SCTLR_read__1 ()) (sctlrRead1_elTme ())
    (fun w a => { w with SSBS := _get_SCTLRType_DSSBS a })
    (fun _ _ => rfl)

private theorem bind_elrSet1_tme {β : Type} (v : BitVec 64) (f : PUnit → SailM β)
    (hf : ExcNonEl0 PostEl (f ())) :
    ExcNonEl0 TmeOk (Bind.bind (m := SailM) (ELR_set__1 v) f) :=
  ExcNonEl0.bind_elrSet1_tme_of v (NoUserActions.ArmFull.Functions.ELR_set__1 v)
    (elrSet1_elTme v) f hf

theorem takeExc_errCtx (target_el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) :
    ExcNonEl0 ErrCtx (AArch64_TakeException target_el rec ret off) := by
  have herr : ExcErrOnly ErrCtx (AArch64_TakeException target_el rec ret off) := by
    unfold AArch64_TakeException
    refine excErrOnly_bind ?_ (fun w__4 =>
      excErrOnly_bind (ExcNonEl0.assert_exc w__4 _) (fun _ =>
        excErrOnly_skip_halted _ ?_))
    · exc_el [ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.HaveEL target_el)
          (okInv_errCtx_of_errCore (haveEL_errCore target_el)),
        ExcNonEl0.of_noUser_okInv (NoUserActions.ArmFull.Functions.ELUsingAArch32 target_el)
          (okInv_errCtx_of_errCore (elUsingAArch32_errCore target_el))]
    · dsimp (config := { zeta := false, zetaDelta := false }) only
      simp (config := { zeta := false, zetaDelta := false }) only [Bool.false_eq_true, ↓reduceIte]
      exc_el [bind_elrSet1_tme, allint_upd_postEl, ssbs_upd_postEl,
        haveEL_tmeE, elUsingAArch32_tmeE, usingAArch32_tmeE, haveIESB_tmeE,
          sctlrRead_tmeE, haveDoubleFault_tmeE, insertIESB_tmeE, takeUnmasked_tmeE,
          haveBRB_tmeE, brbeExc_tmeE, haveSME_tmeE, maybeZeroSVE_tmeE, maybeZeroReg_tmeE,
          resetSVE_tmeE, getPSR_tmeE, el2Enabled_tmeE, isInHost_tmeE, haveNV_tmeE, haveBTI_tmeE,
          haveNV2_tmeE, haveGCS_tmeE, getEXLOCKEN_tmeE, reportExc_tmeE, vbarRead_tmeE,
          constrainBool_tmeE, elrSet1_tmeE, spsrSet_tmeE, secStateAtEL_tmeE, branchTo_tmeE,
            writeReg_pstate_tme,
          elUsingAArch32_postEl, haveFeatNMI_postEl, sctlrRead1_postEl, havePAN_postEl,
          elIsInHost_postEl, haveUAO_postEl, haveBTI_postEl, haveSSBS_postEl, haveMTE_postEl,
          elrSet1_postEl, spsrSet_postEl, vbarRead1_postEl, branchTo_postEl, takeUnmasked_postEl,
          writeReg_btypeNext_postEl, writeReg_btypeTaken_postEl, writeReg_branchTaken_postEl,
          writeReg_shouldSS_postEl, writeReg_shouldIT_postEl,
          checkExcCatch_postEl, endOfInstr_postEl]
  intro s hs
  cases h : AArch64_TakeException target_el rec ret off s with
  | ok v t => exact (takeExc_noRet target_el rec ret off s v t h).elim
  | error e t => exact herr s e t hs h

end IsaWitness.Std.Mem.MemReadOk
