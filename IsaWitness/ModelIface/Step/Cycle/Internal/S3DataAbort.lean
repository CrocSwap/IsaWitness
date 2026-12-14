/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Translate.Proof

namespace IsaWitness.ModelIface.Step.S3DataAbort
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable [IsaWitness.ModelIface.Step.StepFacts]

private def debugReadFrame_da (s : State) := (s.regs, s.mem, s.tags, s.events)

source_success_projection_frame securityAt_rmte_da :
  (fun (el : BitVec 2) => SecurityStateAtEL el) using debugReadFrame_da

private def savedControls_da (r : Regs) :=
  (r.FeatureImpl, Register.SCR_EL3.get r, Register.MDSCR_EL1.get r,
   Register.SPESampleInFlight.get r, Register.ShouldAdvanceIT.get r, r.«__ThisInstrEnc»)

private def changesControls_da (loc : Loc) : Bool :=
  decide (loc = .field .FeatureImpl ∨ loc = .bBitVec_64 .SCR_EL3 ∨
    loc = .bBitVec_64 .MDSCR_EL1 ∨ loc = .bBool .SPESampleInFlight ∨
    loc = .field .ShouldAdvanceIT ∨ loc = .field .__ThisInstrEnc)

private theorem copy_controls_da (loc : Loc) (s t : Regs) (kept : changesControls_da loc = false) :
    savedControls_da (loc.copy s t) = savedControls_da t := by
  have avoid : ¬ (loc = .field .FeatureImpl ∨ loc = .bBitVec_64 .SCR_EL3 ∨
      loc = .bBitVec_64 .MDSCR_EL1 ∨ loc = .bBool .SPESampleInFlight ∨
      loc = .field .ShouldAdvanceIT ∨ loc = .field .__ThisInstrEnc) := of_decide_eq_false kept
  cases loc with
  | field name =>
    cases name <;> first
      | rfl
      | exact (avoid (.inl rfl)).elim
      | exact (avoid (.inr (.inr (.inr (.inr (.inl rfl)))))).elim
      | exact (avoid (.inr (.inr (.inr (.inr (.inr rfl)))))).elim
  | bBitVec_64 k =>
    have scr : k ≠ .SCR_EL3 := fun eq => avoid (.inr (.inl (congrArg _ eq)))
    have md : k ≠ .MDSCR_EL1 := fun eq => avoid (.inr (.inr (.inl (congrArg _ eq))))
    simp [savedControls_da, Loc.copy, Register.SCR_EL3, Register.MDSCR_EL1, Regs.ref_BitVec_64,
      RegMap.set, Ne.symm scr, Ne.symm md]
  | bBool k =>
    have idle : k ≠ .SPESampleInFlight :=
      fun eq => avoid (.inr (.inr (.inr (.inl (congrArg _ eq)))))
    simp [savedControls_da, Loc.copy, Register.SPESampleInFlight, Regs.ref_Bool,
      RegMap.set, Ne.symm idle]
  | _ => rfl

private theorem restore_controls_da (fp : Footprint) (s t : Regs)
    (disjoint : ∀ loc ∈ fp, changesControls_da loc = false) :
    savedControls_da (fp.restore s t) = savedControls_da t := by
  induction fp generalizing t with
  | nil => rfl
  | cons loc rest ih =>
    change savedControls_da (Footprint.restore rest s (loc.copy s t)) = savedControls_da t
    rw [ih _ (fun k hk => disjoint k (List.mem_cons_of_mem _ hk)),
      copy_controls_da _ _ _ (disjoint _ List.mem_cons_self)]

private theorem modelControls_restore_da {el : BitVec 2} (target : el = EL1 ∨ el = EL2)
    (r t : Regs) :
    savedControls_da
      ((entryFootprint el
        (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).restore r t) =
      savedControls_da t := by
  apply restore_controls_da
  intro loc member
  have hAll : ((entryFootprint el
      (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
      fun l => !changesControls_da l) = true := by
    rcases target with rfl | rfl <;> decide
  have valid := List.all_eq_true.mp hAll loc member
  cases h : changesControls_da loc <;> simp_all

private theorem pstateEL_da (q : EntryQ) (el : BitVec 2) (p : ProcState) :
    (entryPState q el p).EL = el := by
  simp only [entryPState, apply_ite ProcState.EL, ite_self]
  repeat' split <;> rfl

private theorem catchQuiet_of_off_da (s t : State) (off : Debug.Off s) (hr : t.regs = s.regs) :
    CatchQuiet t := by
  obtain ⟨u, hu, _⟩ := off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDECCR_read, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu
  have hval := (EStateM.Result.ok.inj hu).1
  have hsub : BitVec.updateSubrange (Register._EDECCR.get s.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32) =
      (Register.OSECCR_EL1.get s.regs).extractLsb' 0 32 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.slice,
      BitVec.getElem_extractLsb', hi]
  change (t.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
  rw [hr]
  simpa only [Register.OSECCR_EL1, Regs.ref_BitVec_64] using hsub.symm.trans hval

private theorem halted_of_off_da (s : State) (off : Debug.Off s) :
    haltedAt s.regs = false := by
  obtain ⟨w, hans, _, _, hst⟩ := off.noHalt.edscr
  obtain ⟨u, hu, _⟩ := hans s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu
  have hw := (EStateM.Result.ok.inj hu).1
  unfold haltedAt; dsimp only; rw [hw]
  rcases hst with h1 | h1 <;> simp [h1]

private theorem el2Enabled_haveEL_da (s : State) (h : (el2Enabled s).1 = true) :
    haveEL s.regs EL2 = true := by
  cases available : haveEL s.regs EL2
  · simp [el2Enabled, available] at h
  · rfl

private theorem entryCtx_of_ready_da (s before : State) (hr : before.regs = s.regs)
    (phase : CycleExecReady s) (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (levels : target = EL1 ∨ target = EL2)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true) :
    Iesb.EntryCtx target before := by
  have user := phase.1.user
  have off := phase.1.off
  have noRme := phase.2.1
  have levelNotZero : target ≠ EL0 := by rcases levels with rfl | rfl <;> decide
  have available : haveEL s.regs target = true := by
    rcases levels with rfl | rfl
    · rfl
    · exact el2Enabled_haveEL_da s (targetEnabled rfl)
  have enabled (targetIs2 : target = EL2) : (el2Enabled before).1 = true :=
    (el2Enabled_congr s before hr user.noAArch32Above.2.2).trans (targetEnabled targetIs2)
  have no32 : noAArch32Above before.regs := hr ▸ user.noAArch32Above
  have hHalt : haltedAt s.regs = false := halted_of_off_da s off
  refine ⟨?_, ?_, ?_, levelNotZero, hr ▸ user.aarch64, ?_, ?_, ?_⟩
  · change HaveEL target before = .ok true before
    rw [IsaWitness.Std.Regime.haveEL_run, hr, available]
  · have frame := elUsing_frame target before
    refine ⟨(elUsing target before).2, ?_, frame.1, frame.2.1, frame.2.2.2.2.2.2, frame.2.2.1⟩
    rw [elUsing_run _ _ levelNotZero, elUsing_false _ _ no32 levelNotZero]
  · rw [hr, user.el0]; exact Nat.zero_le _
  · change Halted () before = .ok false before
    rw [IsaWitness.Std.halted_run, hr, hHalt]
  · exact Or.inl (by
      unfold HaveTME
      simpa only [show featureAt before.regs .FEAT_TME = false from hr ▸ noTme]
        using isFeatureImplemented_query .FEAT_TME before)
  · obtain ⟨value, final, ran⟩ := securityAtEL_noRme_ok target before (hr ▸ noRme) no32 enabled
    have hfr := securityAt_rmte_da target before value final ran
    exact ⟨value, final, ran, congrArg Prod.fst hfr, congrArg (·.2.1) hfr,
      congrArg (·.2.2.1) hfr, congrArg (·.2.2.2) hfr⟩

private theorem entry_post_controls_da {s entry t : State} {el : BitVec 2}
    {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (hr : entry.regs = s.regs) (phase : CycleExecReady s)
    (levels : el = EL1 ∨ el = EL2) (hEl2 : el = EL2 → (el2Enabled s).1 = true)
    (receipt : Iesb.Receipt Iesb.entrySub el rec ret off entry t) :
    t.regs.PSTATE.EL = el ∧
    Register.ShouldAdvanceIT.get t.regs = Register.ShouldAdvanceIT.get s.regs ∧
    t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∧
    Register.SPESampleInFlight.get t.regs = false ∧
    (t.regs.ShouldAdvanceSS = true →
      featureAt t.regs .FEAT_RME = false ∧ haveEL t.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
      noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
      (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1) := by
  obtain ⟨q, d, _, _, _, ps, _, _, fp, _, _⟩ := receipt
  have saved := modelControls_restore_da levels entry.regs t.regs
  rw [fp, hr] at saved
  have feats : t.regs.FeatureImpl = s.regs.FeatureImpl := (congrArg Prod.fst saved).symm
  have scr : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs :=
    (congrArg (fun p => p.2.1) saved).symm
  have mdscr : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs :=
    (congrArg (fun p => p.2.2.1) saved).symm
  have spe : Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs :=
    (congrArg (fun p => p.2.2.2.1) saved).symm
  have it : Register.ShouldAdvanceIT.get t.regs = Register.ShouldAdvanceIT.get s.regs :=
    (congrArg (fun p => p.2.2.2.2.1) saved).symm
  have enc : t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» :=
    (congrArg (fun p => p.2.2.2.2.2) saved).symm
  have hEL : t.regs.PSTATE.EL = el := by rw [ps]; exact pstateEL_da q el entry.regs.PSTATE
  have hFeat : ∀ f, featureAt t.regs f = featureAt s.regs f := fun f => by
    unfold featureAt; rw [feats]
  refine ⟨hEL, it, enc, spe.trans phase.1.off.speIdle, fun _ => ?_⟩
  refine ⟨(hFeat .FEAT_RME).trans phase.2.1, ?_, ?_, ?_,
    (hFeat .FEAT_AA64EL0).trans phase.1.user.aa64el0, ?_, ?_⟩
  · unfold haveEL; simp only [hFeat]; exact phase.2.2.1
  · rw [scr]; exact phase.2.2.2
  · refine ⟨(hFeat .FEAT_AA32EL1).trans phase.1.user.noAArch32Above.1,
      (hFeat .FEAT_AA32EL2).trans phase.1.user.noAArch32Above.2.1,
      (hFeat .FEAT_AA32EL3).trans phase.1.user.noAArch32Above.2.2⟩
  · intro h2
    have hel2 : el = EL2 := hEL.symm.trans h2
    have hrun := hEl2 hel2
    have hHas2 : haveEL s.regs EL2 = true := el2Enabled_haveEL_da s hrun
    have hAA64EL2 : featureAt s.regs .FEAT_AA64EL2 = true := by
      simp [haveEL, EL2, EL0, EL1, phase.1.user.noAArch32Above.2.1] at hHas2
      exact hHas2
    have hNs : _get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get s.regs)) = 1#1 := phase.2.2.2
    unfold el2At hasEL2 nonSecure
    simp only [hFeat, scr, hAA64EL2, hNs, beq_self_eq_true, Bool.or_true, Bool.true_or,
      Bool.and_true]
  · rw [mdscr]; exact phase.1.off.mdscr.1

theorem dataAbort_take_log (s before : State) (va : BitVec 64) (fault : FaultRecord)
    (phase : CycleExecReady s) (lcfg : EntryLivenessConfig s.regs)
    (noTme : featureAt s.regs .FEAT_TME = false) (noNv2 : featureAt s.regs .FEAT_NV2 = false)
    (notT16 : s.regs.«__ThisInstrEnc» ≠ .__T16) (hregs : before.regs = s.regs)
    (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry tE : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧
      entry.regs = s.regs ∧ entry.mem = before.mem ∧ entry.tags = before.tags ∧
      entry.events = before.events.push (.takeException (some fault)) ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec before.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) tE ∧
      tE.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec before.regs._PC 0 entry tE ∧
      Register.ShouldAdvanceIT.get tE.regs = Register.ShouldAdvanceIT.get s.regs ∧
      tE.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∧
      Register.SPESampleInFlight.get tE.regs = false ∧
      (tE.regs.ShouldAdvanceSS = true →
        featureAt tE.regs .FEAT_RME = false ∧ haveEL tE.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
        noAArch32Above tE.regs ∧ featureAt tE.regs .FEAT_AA64EL0 = true ∧
        (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1) := by
  have huserB : Debug.UserCtx before := by
    have h := phase.1.user
    exact ⟨hregs.symm ▸ h.el0, hregs.symm ▸ h.aarch64, hregs.symm ▸ h.noAArch32Above,
      hregs.symm ▸ h.securityEncoding, hregs.symm ▸ h.aa64el0, hregs.symm ▸ h.pmuCounters⟩
  have hlead := dataAbort_handoff_with_record va fault before huserB shape data
    (hregs.symm ▸ noNv2) (hregs.symm ▸ lcfg.2.2.2.2.2.1)
  obtain ⟨action, mid, ⟨rec, htype, hpav, rfl⟩, same, hEq⟩ := hlead
  let entry : State := { mid with events := mid.events.push (.takeException (some fault)) }
  have hte : take_exception (some fault) mid = .ok () entry := rfl
  have hregsE : entry.regs = s.regs := same.1.trans hregs
  have hmemE : entry.mem = before.mem := same.2.1
  have htagsE : entry.tags = before.tags := same.2.2.1
  let tel := abortTarget (el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
  have hlevels : tel = EL1 ∨ tel = EL2 := by
    unfold tel abortTarget
    cases (el2Enabled before).1 <;> cases (Register.HCR_EL2.get before.regs).getLsbD 27 <;> decide
  have hel2 : tel = EL2 → (el2Enabled s).1 = true := by
    intro h2
    have heq : (el2Enabled s).1 = (el2Enabled before).1 :=
      (el2Enabled_congr s before hregs phase.1.user.noAArch32Above.2.2).symm
    unfold tel abortTarget at h2
    cases he : (el2Enabled before).1
    · simp [he, EL1, EL2] at h2
    · exact heq.trans he
  have hctx := entryCtx_of_ready_da s entry hregsE phase noTme tel hlevels hel2
  have hquiet := catchQuiet_of_off_da s entry phase.1.off hregsE
  have hrec : EntryLivenessRecord entry.regs rec := by
    refine ⟨?_, fun _ => hregsE.symm ▸ notT16, hpav⟩
    rw [entryLivenessKind_iff, htype]; simp
  obtain ⟨tE, hTake⟩ := takeException_el0_taken tel rec before.regs._PC 0 entry hctx hquiet
    (hregsE.symm ▸ phase.1.user.el0) (hregsE.symm ▸ lcfg) hrec
  have hAbort : AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) tE := by
    rw [hEq]; simp only [bind, EStateM.bind, hte]; exact hTake
  have hReceipt : Iesb.Receipt Iesb.entrySub tel rec before.regs._PC 0 entry tE :=
    ((Iesb.takeException_observed tel rec before.regs._PC 0 entry hctx hquiet).2
      (.Error_ExceptionTaken ()) tE hTake).2
  obtain ⟨hEL, hIT, hEnc, hSpe, hSS⟩ :=
    entry_post_controls_da hregsE phase hlevels hel2 hReceipt
  exact ⟨tel, rec, entry, tE, hlevels, htype, hregsE, hmemE, htagsE,
    congrArg (fun es => es.push (.takeException (some fault))) same.2.2.2, hctx, hquiet,
    hTake, hAbort, hEL, hReceipt, hIT, hEnc, hSpe, hSS⟩

theorem dataAbort_take_pf (s before : State) (va : BitVec 64) (fault : FaultRecord)
    (phase : CycleExecReady s) (lcfg : EntryLivenessConfig s.regs)
    (noTme : featureAt s.regs .FEAT_TME = false) (noNv2 : featureAt s.regs .FEAT_NV2 = false)
    (notT16 : s.regs.«__ThisInstrEnc» ≠ .__T16) (hregs : before.regs = s.regs)
    (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry tE : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧
      entry.regs = s.regs ∧ entry.mem = before.mem ∧ entry.tags = before.tags ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec before.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) tE ∧
      tE.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec before.regs._PC 0 entry tE ∧
      Register.ShouldAdvanceIT.get tE.regs = Register.ShouldAdvanceIT.get s.regs ∧
      tE.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∧
      Register.SPESampleInFlight.get tE.regs = false ∧
      (tE.regs.ShouldAdvanceSS = true →
        featureAt tE.regs .FEAT_RME = false ∧ haveEL tE.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
        noAArch32Above tE.regs ∧ featureAt tE.regs .FEAT_AA64EL0 = true ∧
        (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1) := by
  obtain ⟨el, rec, entry, t, levels, ty, regs, mem, tags, _, rest⟩ :=
    dataAbort_take_log s before va fault phase lcfg noTme noNv2 notT16 hregs shape data
  exact ⟨el, rec, entry, t, levels, ty, regs, mem, tags, rest⟩

theorem alignmentAbort_take_pf (s before : State) (va : BitVec 64) (acc : AccessDescriptor)
    (phase : CycleExecReady s) (lcfg : EntryLivenessConfig s.regs)
    (noTme : featureAt s.regs .FEAT_TME = false) (noNv2 : featureAt s.regs .FEAT_NV2 = false)
    (notT16 : s.regs.«__ThisInstrEnc» ≠ .__T16) (hregs : before.regs = s.regs)
    (noLs64 : acc.ls64 = false) (data : (acc.acctype == .AccessType_IFETCH) = false) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry tE : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧
      entry.regs = s.regs ∧ entry.mem = before.mem ∧ entry.tags = before.tags ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec before.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      (do let f ← AlignmentFault acc; AArch64_Abort va f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      tE.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec before.regs._PC 0 entry tE ∧
      Register.ShouldAdvanceIT.get tE.regs = Register.ShouldAdvanceIT.get s.regs ∧
      tE.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∧
      Register.SPESampleInFlight.get tE.regs = false ∧
      (tE.regs.ShouldAdvanceSS = true →
        featureAt tE.regs .FEAT_RME = false ∧ haveEL tE.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
        noAArch32Above tE.regs ∧ featureAt tE.regs .FEAT_AA64EL0 = true ∧
        (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1) := by
  have hAF : ∃ (f : FaultRecord) (u : State),
      AlignmentFault acc before = .ok f u ∧ u.regs = before.regs ∧
      u.mem = before.mem ∧ u.tags = before.tags ∧
      TranslationFaultShape f ∧ f.access = acc := by
    unfold AlignmentFault
    obtain ⟨f0, u0, h0, hf0⟩ :=
      Runs.frameOk (s := before)
        (FrameOk.bind (FrameOk.occ 1251) (fun l => FrameOk.undefFR l))
        (fun _ _ fr => fr)
    have hgpc : ∃ g, GPCNoFault () u0 = .ok g (bumpState 883 u0) ∧ g.gpf = .GPCF_None := by
      unfold GPCNoFault undefined_GPCFRecord undefined_GPCF internal_pick_at
        PreSail.internal_pick_at undefined_int_at PreSail.undefined_int_at
      simp only [ArmFull.occLabel, occLabel_run, PreSail.chooseAt,
        bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨g, hgpc, hgpf⟩ := hgpc
    let f : FaultRecord := {
      f0 with
      statuscode := .Fault_Alignment, level := 0, access := acc,
      secondstage := false, s2fs1walk := false, write := (!acc.read) && acc.write,
      gpcfs2walk := false, gpcf := g }
    refine ⟨f, bumpState 883 u0, ?_, hf0.1, hf0.2.1, hf0.2.2.2.2.2.2,
      ⟨.inr (.inr (.inr (.inr rfl))), by dsimp only [f]; omega, by dsimp only [f]; omega,
        rfl, hgpf, noLs64⟩, rfl⟩
    simp only [bind, EStateM.bind, pure, EStateM.pure] at h0 ⊢; rw [h0]; simp only [hgpc]; rfl
  obtain ⟨f, u, hAf, hrU, hmU, htU, hShape, hAcc⟩ := hAF
  obtain ⟨el, rec, entry, tE, hLv, hTy, hrE, hmE, htE, hCtx, hQ, hTake, hAb, hEL, hRec,
    hIT, hEnc, hSpe, hSS⟩ :=
    dataAbort_take_pf s u va f phase lcfg noTme noNv2 notT16 (hrU.trans hregs) hShape
      (by rw [hAcc]; exact data)
  rw [hrU] at hTake hRec
  exact ⟨el, rec, entry, tE, hLv, hTy, hrE, hmE.trans hmU, htE.trans htU, hCtx, hQ,
    hTake, by simp only [bind, EStateM.bind, hAf]; exact hAb, hEL, hRec, hIT, hEnc, hSpe, hSS⟩

end IsaWitness.ModelIface.Step.S3DataAbort
