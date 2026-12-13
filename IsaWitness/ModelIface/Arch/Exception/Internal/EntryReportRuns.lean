/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.RepSplit
public import IsaWitness.ModelIface.Arch.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Exception.Internal.Svc

public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySecurityState

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! Exception reporting from AArch64 EL0 and entry with branch recording disabled. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std.Exception.Drive (Keeps)

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem entryReportKind_iff (kind : Exception) :
    EntryReportKind kind ↔
      (kind = .Exception_SupervisorCall ∨ kind = .Exception_Uncategorized ∨
        kind = .Exception_InstructionAbort ∨ kind = .Exception_SError ∨
        kind = .Exception_BranchTarget ∨ kind = .Exception_DataAbort ∨ kind = .Exception_SPAlignment
            ∨
        kind = .Exception_AdvSIMDFPAccessTrap ∨ kind = .Exception_FPTrappedException ∨
        kind = .Exception_SoftwareBreakpoint ∨ kind = .Exception_PACFail ∨
      kind = .Exception_PACTrap ∨ kind = .Exception_SystemRegisterTrap ∨ kind = .Exception_WFxTrap)
          :=
  Iff.rfl

theorem entryReportReadsLength_iff (kind : Exception) :
    EntryReportReadsLength kind ↔
      (kind = .Exception_SupervisorCall ∨ kind = .Exception_BranchTarget ∨ kind =
          .Exception_DataAbort ∨
      kind = .Exception_AdvSIMDFPAccessTrap ∨ kind = .Exception_FPTrappedException ∨
      kind = .Exception_SoftwareBreakpoint ∨ kind = .Exception_PACFail ∨
      kind = .Exception_PACTrap ∨ kind = .Exception_SystemRegisterTrap ∨ kind = .Exception_WFxTrap)
          :=
  Iff.rfl

theorem exceptionClass_from_el0_ok (kind : Exception) (el : BitVec 2) (s : State)
    (hKind : EntryReportKind kind)
    (hInstr : EntryReportReadsLength kind → s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hEL : s.regs.PSTATE.EL = EL0) (hTarget : el ≠ EL0)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ ec, Keeps (AArch64_ExceptionClass kind el) s (ec, 1#1) := by
  have hMode := usingAArch32_run s hRW h64
  rcases hKind with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ := thisInstrLength_keeps (bumpState 672
      (bumpState 671 s)) (hInstr (Or.inl rfl))
    refine ⟨21, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]
  · refine ⟨0, bumpState 672 (bumpState 671 s), ?_, rfl, rfl, rfl, rfl⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, assert, PreSail.assert]
  · refine ⟨32, bumpState 672 (bumpState 671 s), ?_, rfl, rfl, rfl, rfl⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, PreSail.readReg_apply, bump_regs, hEL, hTarget,
          assert, PreSail.assert]
  · refine ⟨47, bumpState 672 (bumpState 671 s), ?_, rfl, rfl, rfl, rfl⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, assert, PreSail.assert]

  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) (hInstr (Or.inr (Or.inl rfl)))
    refine ⟨13, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) (hInstr (Or.inr (Or.inr (Or.inl
          rfl))))
    refine ⟨36, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, PreSail.readReg_apply, bump_regs, hEL, hTarget, ht,
          assert, PreSail.assert]
  · refine ⟨38, bumpState 672 (bumpState 671 s), ?_, rfl, rfl, rfl, rfl⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, assert, PreSail.assert]

  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) (hInstr (Or.inr (Or.inr (Or.inr
          (Or.inl rfl)))))
    refine ⟨7, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) (hInstr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl rfl))))))
    refine ⟨44, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) (hInstr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl rfl)))))))
    refine ⟨60, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) (hInstr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    refine ⟨28, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) (hInstr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    refine ⟨9, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) (hInstr (by
          simp [entryReportReadsLength_iff]))
    refine ⟨24, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) (hInstr (by
          simp [entryReportReadsLength_iff]))
    refine ⟨1, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]

omit hMF in
def reportDraw (n : Nat) (s : State) : BitVec n :=
  oracleChoiceSource.chooseAt (.bitvector n) (nextLabel 6 s) (bumpState 6 s).choiceState

theorem reportDraw64 (s : State) :
    __UNKNOWN_bits 64 s = .ok (reportDraw 64 s) (bumpState 6 s) := rfl

theorem reportDraw44 (s : State) :
    __UNKNOWN_bits 44 s = .ok (reportDraw 44 s) (bumpState 6 s) := rfl

omit hMF in
abbrev ReportRun (action : SailM Unit) (s : State) : Prop :=
  ∃ t, action s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl ∧ t.regs.PSTATE = s.regs.PSTATE

theorem composeReportRun {first second : SailM Unit} {s : State}
    (hFirst : ReportRun first s)
    (hNext : ∀ t, t.regs.FeatureImpl = s.regs.FeatureImpl → t.regs.PSTATE = s.regs.PSTATE →
        ReportRun second t) :
    ReportRun (first >>= fun _ => second) s := by
  obtain ⟨t, hRun, hFeatures, hPstate⟩ := hFirst
  obtain ⟨out, hTail, hFinal, hPstateFinal⟩ := hNext t hFeatures hPstate
  exact ⟨out, by simp only [bind, EStateM.bind, hRun, hTail], hFinal.trans hFeatures,
      hPstateFinal.trans hPstate⟩

theorem esrSet_ok (el : BitVec 2) (value : BitVec 64) (s : State) (hn : el ≠ EL0) :
    ReportRun (ESR_set el value) s := by
  obtain e | rfl | rfl | rfl := bv2_cases el
  · exact False.elim (hn e)
  all_goals exact ⟨_, rfl, rfl, rfl⟩

theorem farSet_ok (el : BitVec 2) (value : BitVec 64) (s : State) (hn : el ≠ EL0) :
    ReportRun (FAR_set el value) s := by
  obtain e | rfl | rfl | rfl := bv2_cases el
  · exact False.elim (hn e)
  all_goals exact ⟨_, rfl, rfl, rfl⟩

theorem repHead_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hKind : EntryReportKind rec.exceptype)
    (hInstr : EntryReportReadsLength rec.exceptype → s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hEL : s.regs.PSTATE.EL = EL0) (hTarget : el ≠ EL0)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ReportRun (repHead rec el) s := by
  obtain ⟨ec, v, hClass, hRegs, _, _, _⟩ :=
    exceptionClass_from_el0_ok rec.exceptype el (bumpState 681 (bumpState 680 s)) hKind hInstr hEL
        hTarget hRW h64
  have hFeatures : v.regs.FeatureImpl = s.regs.FeatureImpl := congrArg Regs.FeatureImpl hRegs
  unfold ReportRun
  simp only [repHead, bind, EStateM.bind, occLabel_run, PreSail.undefined_int_at,
    PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get, get, getThe, MonadStateOf.get,
        pure_apply, hClass]
  obtain ⟨t, ht, hf, hp⟩ := esrSet_ok el _ v hTarget
  exact ⟨t, ht, hf.trans hFeatures, hp.trans (congrArg Regs.PSTATE hRegs)⟩

omit hMF in
def reportFar (rec : ExceptionRecord) (el : BitVec 2) : SailM Unit := do
  let k := rec.exceptype
  if k == .Exception_InstructionAbort || (k == .Exception_PCAlignment || (k == .Exception_DataAbort
      ||
      (k == .Exception_NV2DataAbort || (k == .Exception_NV2Watchpoint || (k == .Exception_GPC ||
      k == .Exception_Watchpoint))))) then
    FAR_set el rec.vaddress
  else
    let address ← __UNKNOWN_bits 64
    FAR_set el address

omit hMF in
def reportHpfar (rec : ExceptionRecord) (el : BitVec 2) : SailM Unit := do
  if rec.ipavalid then
    let old ← readReg Register.HPFAR_EL2
    writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange old 47 4 (Sail.BitVec.extractLsb
        rec.ipaddress 55 12))
    let secure ← (do
      if ← IsSecureEL2Enabled () then
        let ss ← CurrentSecurityState ()
        pure (ss == .SS_Secure)
      else pure false)
    if secure then
      let value ← readReg Register.HPFAR_EL2
      writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange value 63 63 rec.NS)
    else
      let value ← readReg Register.HPFAR_EL2
      writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange value 63 63 0#1)
  else
    if el == EL2 then
      let old ← readReg Register.HPFAR_EL2
      let bits ← __UNKNOWN_bits 44
      writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange old 47 4 bits)
    else pure ()

omit hMF in
def reportPfar (el : BitVec 2) : SailM Unit := do
  let write ← if ← HavePFAR () then pure true else
    (pure ((← HaveRME ()) && (el == EL3)))
  if write then
    let address ← __UNKNOWN_bits 64
    PFAR_set el address
  else pure ()

theorem repTail_split_quiet (rec : ExceptionRecord) (el : BitVec 2)
    (hPa : rec.pavalid = false) :
    repTail rec el = (do reportFar rec el; reportHpfar rec el; reportPfar el) := by
  simp only [repTail, hPa, Bool.false_eq_true, ite_false, reportFar, reportHpfar, reportPfar,
      bind_assoc, ite_bind_eq]

theorem reportFar_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State) (hn : el ≠ EL0) :
    ReportRun (reportFar rec el) s := by
  simp only [reportFar]
  split
  · exact farSet_ok el _ s hn
  · obtain ⟨t, hr, hf, hp⟩ := farSet_ok el (reportDraw 64 s) (bumpState 6 s) hn
    exact ⟨t, by simp only [bind, EStateM.bind, reportDraw64 s, hr], hf, hp⟩

theorem reportHpfar_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hEl : s.regs.PSTATE.EL = EL0) (noRme : featureAt s.regs .FEAT_RME = false)
    (no32 : noAArch32Above s.regs) : ReportRun (reportHpfar rec el) s := by
  unfold reportHpfar
  split
  · let hpfar := Sail.BitVec.updateSubrange (Register.HPFAR_EL2.get s.regs) 47 4
      (Sail.BitVec.extractLsb rec.ipaddress 55 12)
    let u := { s with regs := Register.HPFAR_EL2.set hpfar s.regs }
    let v := (isSecureEL2Enabled u).2
    have hW : writeReg Register.HPFAR_EL2 hpfar s = .ok ⟨⟩ u := rfl
    have hE : IsSecureEL2Enabled () u = .ok (isSecureEL2Enabled u).1 v := isSecureEL2Enabled_run u
    have vRegs : v.regs = u.regs := isSecureEL2Enabled_regs u
    have vRme : featureAt v.regs .FEAT_RME = false := vRegs ▸ noRme
    have vNo32 : noAArch32Above v.regs := vRegs ▸ no32
    have vEl : v.regs.PSTATE.EL = EL0 := vRegs ▸ hEl
    have vRead : readReg Register.PSTATE v = .ok v.regs.PSTATE v := rfl
    obtain ⟨sec, w, hSec⟩ := securityAtEL_noRme_ok EL0 v vRme vNo32 (fun e => by cases e)
    have hCur : CurrentSecurityState () v = .ok sec w := by
      simpa only [CurrentSecurityState, bind, EStateM.bind, vRead, vEl] using hSec
    have wRegs := Iesb.currentSecurity_regs v
    rw [hCur] at wRegs
    change w.regs = v.regs at wRegs
    have hd : readReg Register.HPFAR_EL2 s = .ok (Register.HPFAR_EL2.get s.regs) s := rfl
    have hH : Sail.BitVec.updateSubrange (Register.HPFAR_EL2.get s.regs) 47 4
        (Sail.BitVec.extractLsb rec.ipaddress 55 12) = hpfar := rfl
    unfold ReportRun
    cases h : (isSecureEL2Enabled u).1 <;>
      simp only [bind, EStateM.bind, hd, hH, hW, hE, h, Bool.false_eq_true, ite_false, ite_true,
        pure_apply, hCur] <;>
      (first
       | split <;> exact ⟨_, rfl, by simp only [wRegs, vRegs] <;> rfl, by
           simp only [wRegs, vRegs] <;> rfl⟩
       | exact ⟨_, rfl, by simp only [vRegs] <;> rfl, by simp only [vRegs] <;> rfl⟩)
  · split
    · simp only [ReportRun, bind, EStateM.bind, PreSail.readReg_apply, reportDraw44,
        PreSail.writeReg_apply]
      exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨s, rfl, rfl, rfl⟩

theorem reportPfar_ok (el : BitVec 2) (s : State)
    (hRme : featureAt s.regs .FEAT_RME = false) (hPfar : featureAt s.regs .FEAT_PFAR = false) :
    ReportRun (reportPfar el) s := by
  refine ⟨s, ?_, rfl, rfl⟩
  simp [reportPfar, bind, EStateM.bind, HaveRME, HavePFAR, feature_run, hRme, hPfar, pure_apply]

theorem repTail_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hTarget : el ≠ EL0) (hEL : s.regs.PSTATE.EL = EL0) (hPa : rec.pavalid = false)
    (no32 : noAArch32Above s.regs) (hRme : featureAt s.regs .FEAT_RME = false) (hPfar : featureAt
        s.regs .FEAT_PFAR = false) :
    ReportRun (repTail rec el) s := by
  rw [repTail_split_quiet rec el hPa]
  refine composeReportRun (reportFar_ok rec el s hTarget) fun t features pstate => ?_
  have tRme : featureAt t.regs .FEAT_RME = false := by simpa only [featureAt, features] using hRme
  have tNo32 : noAArch32Above t.regs := by
      simpa only [noAArch32Above, featureAt, features] using no32
  have tEL : t.regs.PSTATE.EL = EL0 := by rw [pstate, hEL]
  refine composeReportRun (reportHpfar_ok rec el t tEL tRme tNo32) fun v more _ => ?_
  have together : v.regs.FeatureImpl = s.regs.FeatureImpl := more.trans features
  exact reportPfar_ok el v (by simpa [featureAt, together] using hRme)
    (by simpa [featureAt, together] using hPfar)

theorem reportException_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hKind : EntryReportKind rec.exceptype)
    (hInstr : EntryReportReadsLength rec.exceptype → s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hEL : s.regs.PSTATE.EL = EL0) (hTarget : el ≠ EL0)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hRme : featureAt s.regs .FEAT_RME = false) (hPfar : featureAt s.regs .FEAT_PFAR = false)
    (no32 : noAArch32Above s.regs) (hPa : rec.pavalid = false) :
    ∃ t, AArch64_ReportException rec el s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl := by
  rw [report_split]
  have hRun : ReportRun (repHead rec el >>= fun _ => repTail rec el) s := by
    refine composeReportRun (repHead_ok rec el s hKind hInstr hEL hTarget hRW h64) fun t features
        pstate => ?_
    exact repTail_ok rec el t hTarget (by rw [pstate, hEL]) hPa
      (by simpa only [noAArch32Above, featureAt, features] using no32)
      (by simpa only [featureAt, features] using hRme)
      (by simpa only [featureAt, features] using hPfar)
  obtain ⟨t, hr, hf, _⟩ := hRun
  exact ⟨t, hr, hf⟩


theorem seg4brbe_off (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int)
    (s : State) (h : featureAt s.regs .FEAT_BRBE = false) :
    seg4brbe el rec ret vo s = .ok () s := by
  simp [seg4brbe, HaveBRBExt, feature_run, h, bind, EStateM.bind, pure_apply]

theorem seg4pre_brbe_off (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int)
    (s : State) (hBrbe : featureAt s.regs .FEAT_BRBE = false)
    (hRep : (!(rec.exceptype == .Exception_IRQ || rec.exceptype == .Exception_FIQ)) = true →
      ∃ t, AArch64_ReportException rec el s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl) :
    ∃ t, seg4pre el rec ret vo s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl := by
  rw [seg4pre_split]
  have hFirst : ∃ t, seg4rep el rec s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl := by
    unfold seg4rep
    split
    · exact hRep ‹_›
    · exact ⟨s, rfl, rfl⟩
  obtain ⟨t, ht, hFeatures⟩ := hFirst
  have hb := seg4brbe_off el rec ret vo t (by simpa only [featureAt, hFeatures] using hBrbe)
  exact ⟨t, by simp only [bind, EStateM.bind, ht, hb], hFeatures⟩

end IsaWitness.Std.Exception
end

