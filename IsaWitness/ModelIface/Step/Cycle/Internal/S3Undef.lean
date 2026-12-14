/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.PacEntry
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SystemTrapClasses
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
import IsaWitness.ModelIface.Step.Agreement.Internal.FlagQueryAgreement

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception
open IsaWitness.Std.UserView IsaWitness.Std.SimdAccess

namespace IsaWitness.ModelIface.Step.S3Undef
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable [IsaWitness.ModelIface.Step.StepFacts]

private def debugReadFrame (s : State) := (s.regs, s.mem, s.tags, s.events)

source_success_projection_frame securityAt_rmte :
  (fun (el : BitVec 2) => SecurityStateAtEL el) using debugReadFrame

source_success_projection_frame sp_rmte :
  (fun (_ : Unit) => StatisticalProfilingEnabled ()) using debugReadFrame

source_success_projection_frame br_rmte :
  (fun (el : BitVec 2) => BranchRecordAllowed el) using debugReadFrame

private def savedControls (r : Regs) :=
  (r.FeatureImpl, Register.SCR_EL3.get r, Register.MDSCR_EL1.get r,
   Register.SPESampleInFlight.get r, Register.ShouldAdvanceIT.get r, r.«__ThisInstrEnc»)

private def changesControls (loc : Loc) : Bool :=
  decide (loc = .field .FeatureImpl ∨ loc = .bBitVec_64 .SCR_EL3 ∨
    loc = .bBitVec_64 .MDSCR_EL1 ∨ loc = .bBool .SPESampleInFlight ∨
    loc = .field .ShouldAdvanceIT ∨ loc = .field .__ThisInstrEnc)

private theorem copy_controls (loc : Loc) (s t : Regs) (kept : changesControls loc = false) :
    savedControls (loc.copy s t) = savedControls t := by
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
    simp [savedControls, Loc.copy, Register.SCR_EL3, Register.MDSCR_EL1, Regs.ref_BitVec_64,
      RegMap.set, Ne.symm scr, Ne.symm md]
  | bBool k =>
    have idle : k ≠ .SPESampleInFlight :=
      fun eq => avoid (.inr (.inr (.inr (.inl (congrArg _ eq)))))
    simp [savedControls, Loc.copy, Register.SPESampleInFlight, Regs.ref_Bool,
      RegMap.set, Ne.symm idle]
  | _ => rfl

private theorem restore_controls (fp : Footprint) (s t : Regs)
    (disjoint : ∀ loc ∈ fp, changesControls loc = false) :
    savedControls (fp.restore s t) = savedControls t := by
  induction fp generalizing t with
  | nil => rfl
  | cons loc rest ih =>
    change savedControls (Footprint.restore rest s (loc.copy s t)) = savedControls t
    rw [ih _ (fun k hk => disjoint k (List.mem_cons_of_mem _ hk)),
      copy_controls _ _ _ (disjoint _ List.mem_cons_self)]

private theorem modelControls_restore {el : BitVec 2} (target : el = EL1 ∨ el = EL2 ∨ el = EL3) (r t
  : Regs) :
    savedControls
      ((entryFootprint el
        (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).restore r t) =
      savedControls t := by
  apply restore_controls
  intro loc member
  have hAll : ((entryFootprint el
      (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
      fun l => !changesControls l) = true := by
    rcases target with rfl | rfl | rfl <;> decide
  have valid := List.all_eq_true.mp hAll loc member
  cases h : changesControls loc <;> simp_all

private theorem pstateEL (q : EntryQ) (el : BitVec 2) (p : ProcState) :
    (entryPState q el p).EL = el := by
  simp only [entryPState, apply_ite ProcState.EL, ite_self]
  repeat' split <;> rfl

private theorem catchQuiet_of_off (s t : State) (off : Debug.Off s) (same : Drive.Same s t) :
    CatchQuiet t := by
  obtain ⟨u, hu, _⟩ := off.noHalt.edeccr t same
  simp only [EDECCR_read, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu
  have hval := (EStateM.Result.ok.inj hu).1
  have hsub : BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32) =
      (Register.OSECCR_EL1.get t.regs).extractLsb' 0 32 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.slice,
      BitVec.getElem_extractLsb', hi]
  change (t.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
  simpa only [Register.OSECCR_EL1, Regs.ref_BitVec_64] using hsub.symm.trans hval

private theorem halted_of_off (s : State) (off : Debug.Off s) :
    haltedAt s.regs = false := by
  obtain ⟨w, hans, _, _, hst⟩ := off.noHalt.edscr
  obtain ⟨u, hu, _⟩ := hans s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu
  have hw := (EStateM.Result.ok.inj hu).1
  unfold haltedAt
  dsimp only
  rw [hw]
  rcases hst with h1 | h1 <;> simp [h1]

private theorem el2Enabled_haveEL (s : State) (h : (el2Enabled s).1 = true) :
    haveEL s.regs EL2 = true := by
  cases available : haveEL s.regs EL2
  · simp [el2Enabled, available] at h
  · rfl

private theorem entryCtx_of_ready (s before : State) (same : Drive.Same s before)
    (phase : CycleExecReady s) (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (levels : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true) :
    Iesb.EntryCtx target before := by
  have user := phase.1.user
  have off := phase.1.off
  have noRme := phase.2.1
  have levelNotZero : target ≠ EL0 := by rcases levels with rfl | rfl | rfl <;> decide
  have available : haveEL s.regs target = true := by
    rcases levels with rfl | rfl | rfl
    · rfl
    · exact el2Enabled_haveEL s (targetEnabled rfl)
    · exact phase.2.2.1
  have enabled (targetIs2 : target = EL2) : (el2Enabled before).1 = true :=
    (el2Enabled_congr s before same.1 user.noAArch32Above.2.2).trans (targetEnabled targetIs2)
  have no32 : noAArch32Above before.regs := same.1 ▸ user.noAArch32Above
  have hHalt : haltedAt s.regs = false := halted_of_off s off
  refine ⟨?_, ?_, ?_, levelNotZero, same.1 ▸ user.aarch64, ?_, ?_, ?_⟩
  · change HaveEL target before = .ok true before
    rw [IsaWitness.Std.Regime.haveEL_run, same.1, available]
  · have frame := elUsing_frame target before
    refine ⟨(elUsing target before).2, ?_, frame.1, frame.2.1, frame.2.2.2.2.2.2, frame.2.2.1⟩
    rw [elUsing_run _ _ levelNotZero, elUsing_false _ _ no32 levelNotZero]
  · rw [same.1, user.el0]; exact Nat.zero_le _
  · change Halted () before = .ok false before
    rw [IsaWitness.Std.halted_run, same.1, hHalt]
  · exact Or.inl (by
      unfold HaveTME
      simpa only [show featureAt before.regs .FEAT_TME = false from same.1 ▸ noTme]
        using isFeatureImplemented_query .FEAT_TME before)
  · obtain ⟨value, final, ran⟩ := securityAtEL_noRme_ok target before (same.1 ▸ noRme) no32 enabled
    have hfr := securityAt_rmte target before value final ran
    exact ⟨value, final, ran, congrArg Prod.fst hfr, congrArg (·.2.1) hfr,
      congrArg (·.2.2.1) hfr, congrArg (·.2.2.2) hfr⟩

private theorem entry_post_controls {s entry t : State} {el : BitVec 2}
    {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (same : Drive.Same s entry) (phase : CycleExecReady s)
    (levels : el = EL1 ∨ el = EL2 ∨ el = EL3) (hEl2 : el = EL2 → (el2Enabled s).1 = true)
    (receipt : Iesb.Receipt Iesb.entrySub el rec ret off entry t) :
    t.regs.PSTATE.EL = el ∧
    Register.ShouldAdvanceIT.get t.regs = Register.ShouldAdvanceIT.get s.regs ∧
    t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∧
    Register.SPESampleInFlight.get t.regs = false ∧
    (t.regs.ShouldAdvanceSS = true →
      featureAt t.regs .FEAT_RME = false ∧
      haveEL t.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
      noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
      (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1) := by
  obtain ⟨q, d, _, _, _, ps, _, _, fp, _, _⟩ := receipt
  have saved := modelControls_restore levels entry.regs t.regs
  rw [fp, same.1] at saved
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
  have hEL : t.regs.PSTATE.EL = el := by rw [ps]; exact pstateEL q el entry.regs.PSTATE
  have hFeat : ∀ f, featureAt t.regs f = featureAt s.regs f := fun f => by
    unfold featureAt; rw [feats]
  refine ⟨hEL, it, enc, spe.trans phase.1.off.speIdle, fun _ => ?_⟩
  refine ⟨(hFeat .FEAT_RME).trans phase.2.1, ?_, ?_, ?_,
    (hFeat .FEAT_AA64EL0).trans phase.1.user.aa64el0,
    ?_, ?_⟩
  · unfold haveEL; simp only [hFeat]; exact phase.2.2.1
  · rw [scr]; exact phase.2.2.2
  · refine ⟨(hFeat .FEAT_AA32EL1).trans phase.1.user.noAArch32Above.1,
      (hFeat .FEAT_AA32EL2).trans phase.1.user.noAArch32Above.2.1,
      (hFeat .FEAT_AA32EL3).trans phase.1.user.noAArch32Above.2.2⟩
  · intro h2
    have hel2 : el = EL2 := hEL.symm.trans h2
    have hrun := hEl2 hel2
    have hHas2 : haveEL s.regs EL2 = true := el2Enabled_haveEL s hrun
    have hAA64EL2 : featureAt s.regs .FEAT_AA64EL2 = true := by
      simp [haveEL, EL2, EL0, EL1, phase.1.user.noAArch32Above.2.1] at hHas2
      exact hHas2
    have hNs : _get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get s.regs)) = 1#1 := phase.2.2.2
    unfold el2At hasEL2 nonSecure
    simp only [hFeat, scr, hAA64EL2, hNs, beq_self_eq_true, Bool.or_true, Bool.true_or,
      Bool.and_true]
  · rw [mdscr]; exact phase.1.off.mdscr.1

private theorem undef_handoff (s : State) (h0 : s.regs.PSTATE.EL = EL0) :
    ∃ (entry : State) (rec : ExceptionRecord),
      Drive.Same s entry ∧
      rec.exceptype = .Exception_Uncategorized ∧
      rec.pavalid = false ∧
      AArch64_UndefinedFault () s =
        AArch64_TakeException
          (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27))
          rec s.regs._PC 0 entry := by
  let u := (el2Enabled s).2
  have hEL2 : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have ur : u.regs = s.regs := el2Enabled_regs s
  have hPC := thisInstrAddr_run u
  have hfr := el2Enabled_frame s
  obtain ⟨exRec, ⟨u2, hSyn, k1, k2, k3, k4⟩, hty, _⟩ :=
    excSyndrome_keeps .Exception_Uncategorized u
  have hpa : exRec.pavalid = false := by
    unfold ExceptionSyndrome at hSyn
    simp only [bind, EStateM.bind, pure, EStateM.pure] at hSyn
    cases hSyn; rfl
  refine ⟨u2, exRec, ⟨k1.trans ur, k2.trans hfr.2.1, k3.trans hfr.2.2.2.2.2.2,
    k4.trans hfr.2.2.1⟩, hty, hpa, ?_⟩
  have rP : ∀ t : State, (PreSail.readReg Register.PSTATE : SailM ProcState) t = .ok t.regs.PSTATE t
      := fun _ => rfl
  have rH : ∀ t : State, (PreSail.readReg Register.HCR_EL2 : SailM (BitVec 64)) t =
      .ok (Register.HCR_EL2.get t.regs) t := fun _ => rfl
  have hBelow : (u2.regs.PSTATE.EL.toNat >b EL1.toNat) = false := by rw [k1, ur, h0]; rfl
  rw [ur] at hPC
  unfold AArch64_UndefinedFault
  cases h2 : (el2Enabled s).1
  · simp only [bind, EStateM.bind, pure, EStateM.pure, rP, h0, beq_self_eq_true, ↓reduceIte,
      hEL2, h2, Bool.false_eq_true, hPC, hSyn, hBelow, undefTarget_eq, Bool.false_and]
    rfl
  · by_cases htge : (Register.HCR_EL2.get s.regs).getLsbD 27 = true
    · have hH : Register.HCR_EL2.get u.regs = Register.HCR_EL2.get s.regs := by rw [ur]
      simp only [bind, EStateM.bind, pure, EStateM.pure, rP, rH, h0, beq_self_eq_true, ↓reduceIte,
        hEL2, h2, hH, hcr_tge_beq, htge, hPC, hSyn, hBelow, undefTarget_eq, Bool.true_and]
      rfl
    · have hH : Register.HCR_EL2.get u.regs = Register.HCR_EL2.get s.regs := by rw [ur]
      simp only [bind, EStateM.bind, pure, EStateM.pure, rP, rH, h0, beq_self_eq_true, ↓reduceIte,
        hEL2, h2, hH, hcr_tge_beq, htge, Bool.false_eq_true, ↓reduceIte, hPC, hSyn, hBelow,
        undefTarget_eq, Bool.true_and]
      rfl

theorem undef_take_pf (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry t : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_Uncategorized ∧
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      AArch64_UndefinedFault () s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 entry t ∧
      Register.SPESampleInFlight.get t.regs = false ∧
      (t.regs.ShouldAdvanceSS = true →
        featureAt t.regs .FEAT_RME = false ∧
        haveEL t.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
        noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
        (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1) := by
  obtain ⟨entry, rec, same, hty, hpa, hEq⟩ := undef_handoff s phase.1.user.el0
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target; rw [undefTarget_eq]; split <;> simp
  have hEl2 : target = EL2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have ctx := entryCtx_of_ready s entry same phase hNoTme target (levels.imp_right Or.inl) hEl2
  have quiet := catchQuiet_of_off s entry phase.1.off same
  have hRec : EntryLivenessRecord entry.regs rec := by
    refine ⟨?_, ?_, hpa⟩
    · rw [hty]; exact .inl (by simp [EntryReportKind])
    · intro hr; rw [hty] at hr; simp [EntryReportReadsLength] at hr
  obtain ⟨t, ht⟩ := takeException_el0_taken target rec s.regs._PC 0 entry ctx quiet
    ((congrArg (fun r : Regs => r.PSTATE.EL) same.1).trans phase.1.user.el0)
    (same.1 ▸ hLive) hRec
  have receipt := ((Iesb.takeException_observed target rec s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t ht).2
  have ⟨hEL, _, _, hSpe, hSS⟩ := entry_post_controls same phase (levels.imp_right Or.inl) hEl2
    receipt
  exact ⟨target, rec, entry, t, levels, hty, same, ctx, quiet, ht, hEq.trans ht, hEL,
    receipt, hSpe, hSS⟩

theorem sys_take_pf [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (enc : s.regs.«__ThisInstrEnc» = .__A64) (el : BitVec 2) (ec : Int)
    (route : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true))
    (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ (rec : ExceptionRecord) (entry t : State),
      (el = 1#2 ∨ el = 2#2) ∧
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      AArch64_SystemAccessTrap el ec s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 entry t ∧
      Register.SPESampleInFlight.get t.regs = false ∧
      (t.regs.ShouldAdvanceSS = true →
        featureAt t.regs .FEAT_RME = false ∧
        haveEL t.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
        noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
        (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1) := by
  have levels : el = EL1 ∨ el = EL2 := route.imp_right And.left
  have upper : el ≠ EL0 := by rcases levels with rfl | rfl | rfl <;> decide
  have avail : haveEL s.regs el = true := by
    rcases route with rfl | ⟨rfl, enabled⟩
    · rfl
    · exact el2Enabled_haveEL s enabled
  have hEl2 : el = EL2 → (el2Enabled s).1 = true := by
    rcases route with rfl | ⟨rfl, enabled⟩
    · intro h; cases h
    · exact fun _ => enabled
  have user := phase.1.user
  obtain ⟨next, entry, ⟨rec, hty, hpa, rfl⟩, same, lead⟩ :=
    Decode.systemTrapClasses_handoff el ec s user.el0 upper avail user.aarch64 user.aa64el0
      supported
  have ctx := entryCtx_of_ready s entry same phase hNoTme el (levels.imp_right Or.inl) hEl2
  have quiet := catchQuiet_of_off s entry phase.1.off same
  have hRec : EntryLivenessRecord entry.regs rec := by
    refine ⟨?_, ?_, hpa⟩
    · rcases hty with h | h | h <;> rw [h] <;> exact .inl (by simp [EntryReportKind])
    · intro _; rw [same.1, enc]; intro h; cases h
  obtain ⟨t, ht⟩ := takeException_el0_taken el rec s.regs._PC 0 entry ctx quiet
    ((congrArg (fun r : Regs => r.PSTATE.EL) same.1).trans phase.1.user.el0)
    (same.1 ▸ hLive) hRec
  have receipt := ((Iesb.takeException_observed el rec s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t ht).2
  have ⟨hEL, _, _, hSpe, hSS⟩ := entry_post_controls same phase (levels.imp_right Or.inl) hEl2
    receipt
  exact ⟨rec, entry, t, levels, same, ctx, quiet, ht, lead.trans ht, hEL,
    receipt, hSpe, hSS⟩

theorem routed_take_pf
    (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (enc : s.regs.«__ThisInstrEnc» = .__A64) (el : BitVec 2)
    (levels : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (hEl2 : el = EL2 → (el2Enabled s).1 = true)
    {m : SailM Unit} {kind : Exception} (hk : EntryReportKind kind)
    (handoff : Lead m s (fun next => ∃ rec : ExceptionRecord, rec.exceptype = kind ∧
      rec.pavalid = false ∧ next = AArch64_TakeException el rec s.regs._PC 0)) :
    ∃ (rec : ExceptionRecord) (entry t : State),
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      m s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 entry t ∧
      Register.SPESampleInFlight.get t.regs = false ∧
      (t.regs.ShouldAdvanceSS = true →
        featureAt t.regs .FEAT_RME = false ∧
        haveEL t.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
        noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
        (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1) := by
  obtain ⟨next, entry, ⟨rec, hty, hpa, rfl⟩, same, lead⟩ := handoff
  have ctx := entryCtx_of_ready s entry same phase hNoTme el levels hEl2
  have quiet := catchQuiet_of_off s entry phase.1.off same
  have hRec : EntryLivenessRecord entry.regs rec := by
    refine ⟨?_, ?_, hpa⟩
    · rw [hty]; exact .inl hk
    · intro _; rw [same.1, enc]; intro h; cases h
  obtain ⟨t, ht⟩ := takeException_el0_taken el rec s.regs._PC 0 entry ctx quiet
    ((congrArg (fun r : Regs => r.PSTATE.EL) same.1).trans phase.1.user.el0)
    (same.1 ▸ hLive) hRec
  have receipt := ((Iesb.takeException_observed el rec s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t ht).2
  have ⟨hEL, _, _, hSpe, hSS⟩ := entry_post_controls same phase levels hEl2 receipt
  exact ⟨rec, entry, t, same, ctx, quiet, ht, lead.trans ht, hEL,
    receipt, hSpe, hSS⟩

theorem pac_take_pf
    (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (enc : s.regs.«__ThisInstrEnc» = .__A64) (el : BitVec 2)
    (route : (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) :
    ∃ (rec : ExceptionRecord) (entry t : State),
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      TrapPACUse el s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 entry t ∧
      Register.SPESampleInFlight.get t.regs = false ∧
      (t.regs.ShouldAdvanceSS = true →
        featureAt t.regs .FEAT_RME = false ∧
        haveEL t.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
        noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
        (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1) := by
  have user := phase.1.user
  have levels : el = EL1 ∨ el = EL2 ∨ el = EL3 := .inr (route.imp And.left And.left)
  have upper : el ≠ EL0 := by rcases levels with rfl | rfl | rfl <;> decide
  have hEl2 : el = EL2 → (el2Enabled s).1 = true := by
    rcases route with ⟨rfl, h⟩ | ⟨rfl, _⟩
    · intro _
      rw [SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0]
      exact h
    · intro h; cases h
  have avail : haveEL s.regs el = true := by
    rcases levels with rfl | rfl | rfl
    · rfl
    · exact el2Enabled_haveEL s (hEl2 rfl)
    · exact phase.2.2.1
  exact routed_take_pf s phase hLive hNoTme enc el levels hEl2 (by simp [EntryReportKind])
    (Decode.pacTrap_handoff el s user.el0 upper avail)

theorem bti_take_at_pf (va : BitVec 52) (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hA64 : s.regs.«__ThisInstrEnc» = .__A64)
    (hNoIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry t : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_BranchTarget ∧
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 entry t ∧
      Register.ShouldAdvanceIT.get t.regs = false ∧
      Register.__ThisInstrEnc.get t.regs = .__A64 ∧
      Register.SPESampleInFlight.get t.regs = false ∧
      (t.regs.ShouldAdvanceSS = true →
        featureAt t.regs .FEAT_RME = false ∧
        haveEL t.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
        noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
        (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1) := by
  obtain ⟨next, entry, ⟨rec, hty, _, hpa, hNext⟩, same, hLead⟩ :=
    branchTargetException_handoff_with_record va s phase.1.user.el0
      phase.1.user.noAArch32Above.2.2
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target; rw [undefTarget_eq]; split <;> simp
  have hEl2 : target = EL2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have ctx := entryCtx_of_ready s entry same phase hNoTme target (levels.imp_right Or.inl) hEl2
  have quiet := catchQuiet_of_off s entry phase.1.off same
  have hRec : EntryLivenessRecord entry.regs rec := by
    refine ⟨?_, ?_, hpa⟩
    · rw [hty]; exact .inl (by simp [EntryReportKind])
    · intro _; rw [same.1, hA64]; intro h; cases h
  obtain ⟨t, ht⟩ := takeException_el0_taken target rec s.regs._PC 0 entry ctx quiet
    ((congrArg (fun r : Regs => r.PSTATE.EL) same.1).trans phase.1.user.el0)
    (same.1 ▸ hLive) hRec
  have hRun : AArch64_BranchTargetException va s =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rw [hLead, hNext]; exact ht
  have receipt := ((Iesb.takeException_observed target rec s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t ht).2
  have ⟨hEL, hIt, hEnc, hSpe, hSS⟩ := entry_post_controls same phase (levels.imp_right Or.inl) hEl2
    receipt
  exact ⟨target, rec, entry, t, levels, hty, same, ctx, quiet, ht, hRun, hEL, receipt,
    hIt.trans hNoIT, hEnc.trans hA64, hSpe, hSS⟩

theorem bti_take_pf (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hA64 : s.regs.«__ThisInstrEnc» = .__A64)
    (hNoIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry t : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_BranchTarget ∧
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      AArch64_BranchTargetException (pcBits s) s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 entry t ∧
      Register.ShouldAdvanceIT.get t.regs = false ∧
      Register.__ThisInstrEnc.get t.regs = .__A64 ∧
      Register.SPESampleInFlight.get t.regs = false ∧
      (t.regs.ShouldAdvanceSS = true →
        featureAt t.regs .FEAT_RME = false ∧
        haveEL t.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
        noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
        (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1) :=
  bti_take_at_pf (pcBits s) s phase hLive hNoTme hA64 hNoIT

private theorem see_frames (v : Int) :
    Footprint.Frames [Loc.bInt .SEE] (Register.SEE.set v) := by
  intro r
  change (Loc.bInt .SEE).copy r (Register.SEE.set v r) = r
  cases r
  simp only [Loc.copy, Register.SEE, Regs.ref_Int, Regs.mk.injEq, true_and, and_true]
  funext k
  by_cases hk : k = .SEE <;> simp [RegMap.set, hk]

private theorem see_copy_eq (k : Loc) (h : LocAlg.overlap k (.bInt .SEE) = false)
    (v : Int) (r : Regs) : k.copy (Register.SEE.set v r) r = r :=
  LocAlg.frames_unchanged (see_frames v)
    (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact h) r

private theorem see_copy_eq_sym (k : Loc) (h : LocAlg.overlap k (.bInt .SEE) = false)
    (v : Int) (r : Regs) : k.copy r (Register.SEE.set v r) = Register.SEE.set v r :=
  LocAlg.agreeAt_symm (see_copy_eq k h v r)

theorem see_cfgAt_pf (s : State) (v : Int) (va : BitVec 64) :
    Translate.cfgAt {s with regs := Register.SEE.set v s.regs} va = Translate.cfgAt s va := by
  apply IsaWitness.Std.ArchFacts.cfgAtControlLocal
  intro k hk
  have hdis : ∀ x ∈ ArchFacts.translationControlLocs,
      LocAlg.overlap x (.bInt .SEE) = false := by decide
  exact see_copy_eq_sym k (hdis k hk) v s.regs

private theorem same_restore_see {s t' : State} {v : Int}
    (hsame : Drive.Same {s with regs := Register.SEE.set v s.regs} t') :
    let s' := {t' with regs := Register.SEE.set (Register.SEE.get s.regs) t'.regs}
    Drive.Same s s' := by
  refine ⟨?_, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩
  have hr : t'.regs = Register.SEE.set v s.regs := hsame.1
  dsimp only; rw [hr]
  cases s.regs
  simp only [Register.SEE, Regs.ref_Int, Regs.mk.injEq, true_and, and_true]
  funext k
  by_cases hk : k = .SEE <;> simp [RegMap.set, hk]

theorem see_ready_pf {s : State} (v : Int) (h : CycleExecReady s) :
    CycleExecReady {s with regs := Register.SEE.set v s.regs} := by
  let t : State := {s with regs := Register.SEE.set v s.regs}
  have hSR := h.1
  have hNS := h.2
  have hEdscr : ∃ w, Debug.Answers (EDSCR_read ()) t w ∧ _get_EDSCR_Type_HDE w = 0#1 ∧
      _get_EDSCR_Type_TDA w = 0#1 ∧
      (_get_EDSCR_Type_STATUS w = 1#6 ∨ _get_EDSCR_Type_STATUS w = 2#6) := by
    obtain ⟨w, hans, h1, h2, h3⟩ := hSR.off.noHalt.edscr
    refine ⟨w, fun t' hsame => ?_, h1, h2, h3⟩
    have hs := same_restore_see hsame
    obtain ⟨u, hu, _⟩ := hans _ hs
    simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu ⊢
    exact ⟨t', congrArg (fun x => EStateM.Result.ok x t') (EStateM.Result.ok.inj hu).1,
      rfl, rfl, rfl, rfl⟩
  have hEdeccr : Debug.Answers (EDECCR_read ()) t 0#32 := by
    intro t' hsame
    have hs := same_restore_see hsame
    obtain ⟨u, hu, _⟩ := hSR.off.noHalt.edeccr _ hs
    simp only [EDECCR_read, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu ⊢
    exact ⟨t', congrArg (fun x => EStateM.Result.ok x t') (EStateM.Result.ok.inj hu).1,
      rfl, rfl, rfl, rfl⟩
  have hAgBr : ∀ (t' : State), Agree FlagQuery.branchReads
      (Register.SEE.set (Register.SEE.get s.regs) t'.regs) t'.regs := by
    intro t' k hk
    have hdis : ∀ x ∈ FlagQuery.branchReads, LocAlg.overlap x (.bInt .SEE) = false := by decide
    exact see_copy_eq k (hdis k hk) _ t'.regs
  have hSpe : Debug.Answers (StatisticalProfilingEnabled ()) t false := by
    intro t' hsame
    let s' := {t' with regs := Register.SEE.set (Register.SEE.get s.regs) t'.regs}
    have hs : Drive.Same s s' := same_restore_see hsame
    obtain ⟨u, hu, _⟩ := hSR.off.speOff s' hs
    have hRel := actionRequires_run (FlagQuery.statisticalProfilingQuery ())
      (fun _ hl => hl) s' t' (hAgBr t') rfl
    rw [hu] at hRel
    cases ht' : StatisticalProfilingEnabled () t' with
    | error e st => rw [ht'] at hRel; exact hRel.elim
    | ok v st =>
      rw [ht'] at hRel; rcases hRel with ⟨rfl, _, _⟩
      have hfr := sp_rmte () t' false st ht'
      exact ⟨st, ht', congrArg Prod.fst hfr, congrArg (·.2.1) hfr,
        congrArg (·.2.2.1) hfr, congrArg (·.2.2.2) hfr⟩
  have hBrbe : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    intro t' hsame
    let s' := {t' with regs := Register.SEE.set (Register.SEE.get s.regs) t'.regs}
    have hs : Drive.Same s s' := same_restore_see hsame
    obtain ⟨u, hu, _⟩ := hSR.off.brbeOff s' hs
    have hRel := actionRequires_run (FlagQuery.branchRecordAllowedQuery s.regs.PSTATE.EL)
      (fun _ hl => hl) s' t' (hAgBr t') rfl
    rw [hu] at hRel
    cases ht' : BranchRecordAllowed s.regs.PSTATE.EL t' with
    | error e st => rw [ht'] at hRel; exact hRel.elim
    | ok v st =>
      rw [ht'] at hRel; rcases hRel with ⟨rfl, _, _⟩
      have hfr := br_rmte s.regs.PSTATE.EL t' false st ht'
      exact ⟨st, ht', congrArg Prod.fst hfr, congrArg (·.2.1) hfr,
        congrArg (·.2.2.1) hfr, congrArg (·.2.2.2) hfr⟩
  exact ⟨{
    off := {
      mdscr := hSR.off.mdscr
      noHalt := { edscr := hEdscr, edeccr := hEdeccr, edecr := hSR.off.noHalt.edecr }
      speOff := hSpe
      speIdle := hSR.off.speIdle
      brbeOff := hBrbe }
    user := {
      el0 := hSR.user.el0
      aarch64 := hSR.user.aarch64
      noAArch32Above := hSR.user.noAArch32Above
      securityEncoding := hSR.user.securityEncoding
      aa64el0 := hSR.user.aa64el0
      pmuCounters := hSR.user.pmuCounters }
    cycle := {
      emulatorOff := hSR.cycle.emulatorOff
      edesrZero := hSR.cycle.edesrZero }
    btt := hSR.btt }, hNS⟩

theorem see_same_ready_pf {s s' : State} (hr : s'.regs = s.regs) (hm : s'.mem = s.mem)
    (ht : s'.tags = s.tags) (he : s'.events = s.events) (h : CycleExecReady s) :
    CycleExecReady s' := by
  have hSame : Drive.Same s s' := ⟨hr, hm, ht, he⟩
  have hAns : ∀ {α : Type} {q : SailM α} {v : α}, Debug.Answers q s v → Debug.Answers q s' v :=
    fun hans t ht' => hans t ⟨ht'.1.trans hr, ht'.2.1.trans hm, ht'.2.2.1.trans ht,
      ht'.2.2.2.trans he⟩
  obtain ⟨w, hed, h1, h2, h3⟩ := h.1.off.noHalt.edscr
  exact ⟨{
    off := {
      mdscr := hr ▸ h.1.off.mdscr
      noHalt := {
        edscr := ⟨w, hAns hed, h1, h2, h3⟩
        edeccr := hAns h.1.off.noHalt.edeccr
        edecr := hr ▸ h.1.off.noHalt.edecr }
      speOff := hAns h.1.off.speOff
      speIdle := hr ▸ h.1.off.speIdle
      brbeOff := hr ▸ hAns h.1.off.brbeOff }
    user := {
      el0 := hr ▸ h.1.user.el0
      aarch64 := hr ▸ h.1.user.aarch64
      noAArch32Above := hr ▸ h.1.user.noAArch32Above
      securityEncoding := hr ▸ h.1.user.securityEncoding
      aa64el0 := hr ▸ h.1.user.aa64el0
      pmuCounters := hr ▸ h.1.user.pmuCounters }
    cycle := hr ▸ h.1.cycle
    btt := hr ▸ h.1.btt }, hr ▸ h.2⟩

theorem see_same_cfgAt_pf {s s' : State} (va : BitVec 64) (hr : s'.regs = s.regs) :
    Translate.cfgAt s' va = Translate.cfgAt s va := by
  apply IsaWitness.Std.ArchFacts.cfgAtControlLocal
  intro k _
  rw [hr]; exact LocAlg.copy_self k s.regs

end IsaWitness.ModelIface.Step.S3Undef
