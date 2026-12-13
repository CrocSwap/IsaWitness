/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryHeadRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySErrorRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySyncRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReadRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostPstate
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl1Frame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl2Frame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl3Frame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
public import IsaWitness.ModelIface.Core.Tools.ReadCongr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! Forward execution from the AArch64 EL0 entry cut to the architectural exception outcome. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.SimdAccess IsaWitness.Std.Mem
    IsaWitness.Std.Kit.StepRuntime
namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

omit hMF in
def livenessControls (r : Regs) :=
  (r.FeatureImpl, Register.SCR_EL3.get r, r.«__ThisInstrEnc»)

-- Adapted from the control-register projection in CycleEntryEpilogue.
omit hMF in
def changesControls (l : Loc) : Bool :=
  decide (l = .field .FeatureImpl ∨ l = .bBitVec_64 .SCR_EL3 ∨ l = .field .«__ThisInstrEnc»)

theorem copy_controls (l : Loc) (s t : Regs) (h : changesControls l = false) :
    livenessControls (l.copy s t) = livenessControls t := by
  have miss : ¬ (l = .field .FeatureImpl ∨ l = .bBitVec_64 .SCR_EL3 ∨ l = .field .«__ThisInstrEnc»)
      :=
    of_decide_eq_false h
  cases l with
  | field name =>
    cases name <;> first | rfl | exact (miss (.inl rfl)).elim | exact (miss (.inr (.inr rfl))).elim
  | bBitVec_64 k =>
    have scr : k ≠ .SCR_EL3 := fun eq => miss (.inr (.inl (congrArg _ eq)))
    simp [livenessControls, Loc.copy, Register.SCR_EL3, Regs.ref_BitVec_64, RegMap.set, scr, Ne.symm scr]
  | _ => rfl

theorem restore_controls (fp : Footprint) (s t : Regs)
    (disjoint : ∀ loc ∈ fp, changesControls loc = false) :
    livenessControls (fp.restore s t) = livenessControls t := by
  induction fp generalizing t with
  | nil => rfl
  | cons loc rest ih =>
    rw [IsaWitness.Std.Exception.restore_cons, ih _ (fun k hk =>
        disjoint k (List.mem_cons_of_mem _ hk)),
      copy_controls _ _ _ (disjoint _ List.mem_cons_self)]

theorem controls_of_restore (fp : Footprint) (s t : Regs)
    (f : fp.restore default s = fp.restore default t)
    (all : (fp.all fun l => !changesControls l) = true) : livenessControls s = livenessControls t := by
  have off (l : Loc) (h : l ∈ fp) : changesControls l = false := by
    have v := List.all_eq_true.mp all l h
    cases hval : changesControls l <;> simp [hval] at v ⊢
  simpa only [restore_controls fp _ _ off] using congrArg livenessControls f

theorem sve_controls (el : BitVec 2) (s t : State) (h : MaybeZeroSVEUppers el s = .ok () t) :
    livenessControls t.regs = livenessControls s.regs := by
  have f := mz_sve el s
  rw [h] at f
  exact controls_of_restore _ _ _ f (by decide)

theorem report_controls (el : BitVec 2) (hne : el ≠ EL0) (r : ExceptionRecord)
    (ret : BitVec 64) (vo : Int) (s t : State) (h : seg4pre el r ret vo s = .ok () t) :
    livenessControls t.regs = livenessControls s.regs := by
  have f := Iesb.seg4pre_frame el hne r ret vo s
  rw [h] at f
  rcases IsaWitness.Std.Kit.Tools.ReadCongr.bv2_cases el with rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals exact controls_of_restore _ _ _ f (by decide)

theorem save_controls (el : BitVec 2) (hne : el ≠ EL0) (r : ExceptionRecord)
    (ret : BitVec 64) (off vo : Int) (psr : BitVec 64) (s t : State)
    (h : head5 el r ret off false false vo psr s = .ok () t) : livenessControls t.regs = livenessControls s.regs :=
        by
  have f := head5_save el hne r ret off false vo psr s
  rw [h] at f
  rcases IsaWitness.Std.Kit.Tools.ReadCongr.bv2_cases el with rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals exact controls_of_restore _ _ _ f (by decide)

theorem postPrefix_controls (el : BitVec 2) :
    Preserves (fun s => livenessControls s.regs) (p5A >>= fun _ =>
        nmiCond el >>= fun b => p5N b >>= fun _ =>
      p5M false >>= fun _ => panCond >>= fun c => p5P c >>= fun _ => pstateTail) := by
  apply bind_preserves
  · exact fun s => controls_of_restore _ _ _ (Iesb.p5A_post s) (by decide)
  intro _
  apply bind_preserves
  · exact fun s => congrArg (fun r => livenessControls r.1) (nmi_rmte el s)
  intro b
  apply bind_preserves
  · exact fun s => controls_of_restore _ _ _ (Iesb.p5N_post b s) (by decide)
  intro _
  apply bind_preserves
  · exact fun s => controls_of_restore _ _ _ (Iesb.p5M_post s) (by decide)
  intro _
  apply bind_preserves
  · exact fun s => congrArg (fun r => livenessControls r.1) (pan_rmte s)
  intro b
  apply bind_preserves
  · exact fun s => controls_of_restore _ _ _ (Iesb.p5P_post b s) (by decide)
  intro _
  exact fun s => controls_of_restore _ _ _ (Iesb.pstateTail_post s) (by decide)

theorem entryCtx_el2_on (s : State) (hc : Iesb.EntryCtx EL2 s)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs) :
    (el2Enabled s).1 = true := by
  have h2 := hc.haveEL
  unfold IsaWitness.Std.Exception.Query at h2
  rw [IsaWitness.Std.Regime.haveEL_run, EStateM.Result.ok.injEq] at h2
  cases h3 : haveEL s.regs EL3
  · simp [el2Enabled, h2.1, h3]
  · cases hg : (el2Enabled s).1
    · obtain ⟨sec, t, hr, -⟩ := hc.secState
      let q := bumpState 503 s
      have label : ((liftM (PreSail.occLabel 503) : SailME SecurityState ChoiceLabel) :
          SailM (Except (Sail.Error exception ⊕ SecurityState) ChoiceLabel)) s =
          .ok (.ok (nextLabel 503 s)) q := lift_ok _ _ _ _ (occLabel_run _ _)
      have draw (l : ChoiceLabel) :
          ((liftM (undefined_bitvector_at l 2) : SailME SecurityState (BitVec 2)) :
          SailM (Except (Sail.Error exception ⊕ SecurityState) (BitVec 2))) q =
          .ok (.ok (oracleChoiceSource.chooseAt (.bitvector 2) l q.choiceState)) q := lift_ok _ _ _
              _ rfl
      have feat : ((liftM (IsFeatureImplemented .FEAT_RME) : SailME SecurityState Bool) :
          SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) q =
          .ok (.ok false) q := by
        exact lift_ok _ _ _ _ (by simpa [feature_run, q, bump_regs] using noRme)
      have hel : ((liftM (HaveEL EL3) : SailME SecurityState Bool) :
          SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) q =
          .ok (.ok true) q := by
        exact lift_ok _ _ _ _ (by simp [IsaWitness.Std.Regime.haveEL_run, q, bump_regs, h3])
      have h3off : featureAt s.regs .FEAT_AA32EL3 = false := by
        exact no32.2.2
      have qVal : (el2Enabled q).1 = false :=
        (IsaWitness.Std.Exception.el2Enabled_congr s q rfl h3off).trans hg
      have hen : ((liftM (EL2Enabled ()) : SailME SecurityState Bool) :
          SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) q =
          .ok (.ok false) (el2Enabled q).2 := by
        rw [← qVal]
        exact lift_ok _ _ _ _ (el2Enabled_run q)
      have hpu : ((liftM (EStateM.pure () : SailM Unit) : SailME SecurityState Unit) :
          SailM (Except (Sail.Error exception ⊕ SecurityState) Unit)) q = .ok (.ok ()) q :=
        lift_ok _ _ _ _ rfl
      let u := (el2Enabled q).2
      let error : Sail.Error exception := .Assertion "sail-inputs/03-v8_base.sail:4136.39-4136.40"
      have hBad : ((liftM (EStateM.throw error : SailM Unit) : SailME SecurityState Unit) :
          SailM (Except (Sail.Error exception ⊕ SecurityState) Unit)) u = .error error u := rfl
      simp only [EL3] at hel
      simp (config := {decide := true}) [SecurityStateAtEL, SailME.run, PreSail.PreSailME.run,
        HaveRME, bind, EStateM.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
        label, draw, feat, hel, hen, hpu, hBad, error, u, Pure.pure, ExceptT.pure, EStateM.pure,
            sail_ite_apply,
        ArmFull.assert, PreSail.assert, sailThrow, PreSail.sailThrow, EStateM.throw,
            MonadExceptOf.throw, throw, throwThe,
        IsaWitness.Std.Exception.QueryD, EL2, EL3] at hr
    · rfl


theorem seg5_entry_taken (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int) (sync : Bool) (psr : BitVec 64) (s : State)
    (hne : el ≠ EL0) (hEl : haveEL s.regs el = true) (quiet : CatchQuiet s)
    (noGcs : featureAt s.regs .FEAT_GCS = false)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (enabled : el = EL2 → (el2Enabled s).1 = true) :
    ∃ t, seg5 el rec ret off sync false vo psr s = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨u, hHead, pHead, fHead⟩ := head5_gcs_off el rec ret off false false vo psr s hne a64 noGcs
  have ctrlHead := save_controls el hne rec ret off vo psr s u hHead
  have huEl : u.regs.PSTATE.EL = el := congrArg (·.EL) pHead
  have huRW : u.regs.PSTATE.nRW = 0#1 := congrArg (·.nRW) pHead
  have hu32 : noAArch32Above u.regs := by simpa only [noAArch32Above, featureAt, fHead] using no32
  obtain ⟨v, hPrefix, hp⟩ := postPstate_prefix_ok el u hne huEl hu32
  have obs := postPrefix_controls el u
  rw [hPrefix] at obs
  change livenessControls v.regs = livenessControls u.regs at obs
  have vh := obs.trans ctrlHead
  obtain ⟨vf, vscr, _⟩ := by simpa only [livenessControls, Prod.mk.injEq] using vh
  obtain ⟨vEl, vRw, _⟩ := by simpa only [postControl, Prod.mk.injEq] using hp
  have hVEl : v.regs.PSTATE.EL = el := vEl.trans huEl
  have hVRW : v.regs.PSTATE.nRW = 0#1 := vRw.trans huRW
  have vLevel : haveEL v.regs v.regs.PSTATE.EL = true := by
    simpa only [hVEl, haveEL, featureAt, vf] using hEl
  have vNoRme : featureAt v.regs .FEAT_RME = false := by simpa only [featureAt, vf] using noRme
  have vA64 : featureAt v.regs .FEAT_AA64EL0 = true := by simpa only [featureAt, vf] using a64
  have vNo32 : noAArch32Above v.regs := by simpa only [noAArch32Above, featureAt, vf] using no32
  have vON (is2 : v.regs.PSTATE.EL = EL2) : (el2Enabled v).1 = true :=
    (el2Enabled_eq_of_a64_controls s v no32.2.2 a64 vf vscr).trans (enabled (hVEl ▸ is2))
  obtain ⟨w, hVec, wEl, wRw, wF, wScr⟩ :=
    vecTail_entry_ok vo v (hVEl ▸ hne) vLevel vNoRme vNo32 vA64 hVRW vON
  have hPost : post5 el rec ret off false false vo psr u = .ok () w := by
    have hSplit : post5 el rec ret off false false vo psr =
        ((p5A >>= fun _ => nmiCond el >>= fun b => p5N b >>= fun _ =>
          p5M false >>= fun _ =>
              panCond >>= fun c => p5P c >>= fun _ => pstateTail) >>= fun _ => vecTail vo) := by
      simp only [post5_split, p5R_split, bind_assoc]
    rw [hSplit]
    exact (bind_okS hPrefix).trans hVec
  have hHeadQ := head5_osec el rec ret off vo psr s
  have hPostQ := post5_osec el rec ret off vo psr u
  rw [hHead] at hHeadQ
  rw [hPost] at hPostQ
  have wQuiet : CatchQuiet w := by
    change osec u = osec s at hHeadQ
    change osec w = osec u at hPostQ
    change (osec w).extractLsb' 0 32 = 0#32
    rw [hPostQ, hHeadQ]
    exact quiet
  have wRme : featureAt w.regs .FEAT_RME = false := by simpa only [featureAt, wF] using vNoRme
  have wNo32 : noAArch32Above w.regs := by simpa only [noAArch32Above, featureAt, wF] using vNo32
  have wA64 : featureAt w.regs .FEAT_AA64EL0 = true := by simpa only [featureAt, wF] using vA64
  have wON (is2 : w.regs.PSTATE.EL = EL2) : (el2Enabled w).1 = true :=
    (el2Enabled_eq_of_a64_controls v w vNo32.2.2 vA64 wF wScr).trans (vON (wEl ▸ is2))
  obtain ⟨x, hCatch⟩ := checkExceptionCatch_quiet_ok true w wQuiet wRme wNo32 wON
  cases sync
  · refine ⟨x, ?_⟩
    rw [seg5_split]
    simp only [catchEoi, bind, EStateM.bind, hHead, hPost, hCatch]
    rfl
  · have xRegs : x.regs = w.regs := congrArg Prod.fst ((catch_quiet w wQuiet).2 x hCatch)
    have xEl : x.regs.PSTATE.EL = el := by rw [xRegs, wEl, hVEl]
    have xRw : x.regs.PSTATE.nRW = 0#1 := by rw [xRegs, wRw, hVRW]
    have x64 : featureAt x.regs .FEAT_AA64EL0 = true := xRegs ▸ wA64
    obtain ⟨t, hPoll, _⟩ := pollPhysicalSError_entry_ok true x (xEl ▸ hne) xRw x64
    refine ⟨t, ?_⟩
    rw [seg5_split_sync]
    simp only [catchSync, bind, EStateM.bind, hHead, hPost, hCatch, hPoll]
    rfl


theorem EntryLivenessConfig.intro {r : Regs}
    (aa64 : featureAt r .FEAT_AA64EL0 = true) (noAa32El0 : featureAt r .FEAT_AA32EL0 = false)
    (noAa32Above : noAArch32Above r) (noSme : featureAt r .FEAT_SME = false)
    (noRme : featureAt r .FEAT_RME = false) (noPfar : featureAt r .FEAT_PFAR = false)
    (noBrbe : featureAt r .FEAT_BRBE = false) (noGcs : featureAt r .FEAT_GCS = false)
    (vectorLengths : ImplementationParametersWellFormed r) : EntryLivenessConfig r :=
  ⟨aa64, noAa32El0, noAa32Above, noSme, noRme, noPfar, noBrbe, noGcs, vectorLengths⟩

theorem entryLivenessKind_iff (kind : Exception) :
    EntryLivenessKind kind ↔
      ((kind = .Exception_SupervisorCall ∨ kind = .Exception_Uncategorized ∨
        kind = .Exception_InstructionAbort ∨ kind = .Exception_SError ∨
        kind = .Exception_BranchTarget ∨ kind = .Exception_DataAbort ∨ kind = .Exception_SPAlignment
            ∨
        kind = .Exception_AdvSIMDFPAccessTrap ∨ kind = .Exception_FPTrappedException ∨
        kind = .Exception_SoftwareBreakpoint ∨ kind = .Exception_PACFail ∨
        kind = .Exception_PACTrap ∨ kind = .Exception_SystemRegisterTrap ∨ kind =
            .Exception_WFxTrap) ∨
        kind = .Exception_IRQ ∨ kind = .Exception_FIQ) := by
  rw [EntryLivenessKind, entryReportKind_iff]

theorem EntryLivenessRecord.intro {r : Regs} {rec : ExceptionRecord}
    (kind : EntryLivenessKind rec.exceptype)
    (instrLength : EntryReportReadsLength rec.exceptype → r.«__ThisInstrEnc» ≠ .__T16)
    (noPa : rec.pavalid = false) : EntryLivenessRecord r rec :=
  ⟨kind, instrLength, noPa⟩

theorem entryRecord_unadjusted (el : BitVec 2) (rec : ExceptionRecord) (r : Regs)
    (hr : EntryLivenessRecord r rec) (nv2 : Bool) : entryExc el rec nv2 = rec := by
  rcases (entryLivenessKind_iff _).mp hr.1 with
      ((h | h | h | h | h | h | h | h | h | h | h | h | h | h) | h | h) <;>
    simp (config := {decide := true}) [entryExc, h, Bool.and_false]

theorem takeException_el0_taken (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (el0 : s.regs.PSTATE.EL = EL0) (cfg : EntryLivenessConfig s.regs)
    (record : EntryLivenessRecord s.regs rec) :
    ∃ t, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨aa64, noAa32El0, noAa32Above, noSme, noRme, noPfar, noBrbe, noGcs, vectorLengths⟩ := cfg
  obtain ⟨recKind, recInstrLength, recNoPa⟩ := record
  have eNe : el ≠ EL0 := ctx.el_ne0
  have anyEl := ctx.haveEL
  unfold IsaWitness.Std.Exception.Query at anyEl
  rw [IsaWitness.Std.Regime.haveEL_run, EStateM.Result.ok.injEq] at anyEl
  have sON (e : el = EL2) : (el2Enabled s).1 = true := entryCtx_el2_on s (e ▸ ctx) noRme noAa32Above
  obtain ⟨sync, s2, same, hTail⟩ := Iesb.takeException_runs_tail el rec ret off s ctx
  have hA64 : s2.regs.PSTATE.nRW = 0#1 := same ▸ ctx.fromA64
  have entry := takeTail_a64 el rec ret off sync s2 hA64 (same ▸ aa64)
  obtain ⟨u, hSVE⟩ := maybeZeroSVEUppers_ok el s2 eNe (same ▸ el0) (same ▸ noSme) (same ▸ noAa32El0)
    (same ▸ noAa32Above) (same ▸ aa64) (same ▸ vectorLengths)
  have us := (sve_controls el s2 u hSVE).trans (congrArg livenessControls same)
  obtain ⟨uFeat, _, _⟩ := by simpa only [livenessControls, Prod.mk.injEq] using us
  have uPS := mz_pstate el s2
  rw [hSVE] at uPS
  change u.regs.PSTATE = s2.regs.PSTATE at uPS
  have uEL : u.regs.PSTATE.EL = EL0 := by rw [uPS, same, el0]
  have uRW : u.regs.PSTATE.nRW = 0#1 := by rw [uPS, hA64]
  have u64 : featureAt u.regs .FEAT_AA64EL0 = true := by simpa only [featureAt, uFeat] using aa64
  have uNo0 : featureAt u.regs .FEAT_AA32EL0 = false := by
      simpa only [featureAt, uFeat] using noAa32El0
  have uNo32 : noAArch32Above u.regs := by
    simpa only [noAArch32Above, featureAt, uFeat] using noAa32Above
  obtain ⟨v, hVo⟩ := voBlock_from_el0_ok el off u eNe uEL uNo0 uNo32 u64
  have hV := voBlock_regs el off u
  rw [hVo] at hV
  change v.regs = u.regs at hV
  obtain ⟨psr, w, hSp⟩ := spsrBlock_from_el0_ok el rec v (hV ▸ uEL) (hV ▸ uRW) (hV ▸ u64)
  have hW := spsrBlock_regs el rec v
  rw [hSp] at hW
  change w.regs = v.regs at hW
  have wu := hW.trans hV
  have ws : livenessControls w.regs = livenessControls s.regs := (congrArg livenessControls wu).trans us
  obtain ⟨wF, _, wIns⟩ := by simpa only [livenessControls, Prod.mk.injEq] using ws
  have wBrbe : featureAt w.regs .FEAT_BRBE = false := by simpa only [featureAt, wF] using noBrbe
  have wRme : featureAt w.regs .FEAT_RME = false := by simpa only [featureAt, wF] using noRme
  have wPfar : featureAt w.regs .FEAT_PFAR = false := by simpa only [featureAt, wF] using noPfar
  obtain ⟨x, hPre, _⟩ := seg4pre_brbe_off el rec ret (off + 1024) w wBrbe (by
    intro reports
    have kind : EntryReportKind rec.exceptype := by
      rcases recKind with kind | irq | fiq
      · exact kind
      · simp (config := {decide := true}) [irq] at reports
      · simp (config := {decide := true}) [fiq] at reports
    have wInstr (h : EntryReportReadsLength rec.exceptype) : w.regs.«__ThisInstrEnc» ≠ .__T16 :=
      wIns ▸ recInstrLength h
    exact reportException_ok rec el w kind wInstr (wu ▸ uEL) eNe (wu ▸ uRW) (wu ▸ u64)
      wRme wPfar (wu ▸ uNo32) recNoPa)
  have xs := (report_controls el eNe rec ret (off + 1024) w x hPre).trans ws
  obtain ⟨xF, xS, _⟩ := by simpa only [livenessControls, Prod.mk.injEq] using xs
  have xHave : haveEL x.regs el = true := by simpa only [haveEL, featureAt, xF] using anyEl.1
  have xGcs : featureAt x.regs .FEAT_GCS = false := by simpa only [featureAt, xF] using noGcs
  have xRme : featureAt x.regs .FEAT_RME = false := by simpa only [featureAt, xF] using noRme
  have x64 : featureAt x.regs .FEAT_AA64EL0 = true := by simpa only [featureAt, xF] using aa64
  have xNo32 : noAArch32Above x.regs := by
      simpa only [noAArch32Above, featureAt, xF] using noAa32Above
  have xON (is2 : el = EL2) : (el2Enabled x).1 = true :=
    (el2Enabled_eq_of_a64_controls s x noAa32Above.2.2 aa64 xF xS).trans (sON is2)
  have xQuiet : CatchQuiet x := by
    have a := mz_osec el s2
    have b := seg4pre_osec el rec ret (off + 1024) w
    rw [hSVE] at a
    rw [hPre] at b
    change osec u = osec s2 at a
    change osec x = osec w at b
    have c : osec w = osec u := by simp only [osec, wu]
    have d : osec s2 = osec s := by simp only [osec, same]
    change (osec x).extractLsb' 0 32 = 0#32
    rw [b, c, a, d]
    exact quiet
  obtain ⟨t, hEnd⟩ := seg5_entry_taken el rec ret off (off + 1024) sync psr x eNe
    xHave xQuiet xGcs xRme xNo32 x64 xON
  refine ⟨t, ?_⟩
  rw [hTail, entry]
  simp only [bind, EStateM.bind, hSVE]
  rw [seg2_vo]
  simp only [bind, EStateM.bind, hVo]
  rw [seg3_spsr]
  simp only [bind, EStateM.bind, hSp, HaveNV2Ext, feature_run, pure_apply]
  change seg4 el (entryExc el rec (featureAt w.regs .FEAT_NV2)) ret off sync false (off + 1024) psr
      w = _
  rw [entryRecord_unadjusted el rec s.regs ⟨recKind, recInstrLength, recNoPa⟩, seg4_split]
  simp only [bind, EStateM.bind, hPre, hEnd]

end IsaWitness.Std.Exception

