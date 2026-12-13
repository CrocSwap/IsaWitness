/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLiveness
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLiveness
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryHeadRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySErrorRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySyncRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReadRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostPstate
import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl1Frame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl2Frame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl3Frame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
import IsaWitness.ModelIface.Core.Tools.ReadCongr

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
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


open IsaWitness.Std.Exception.Drive (Keeps)
private theorem vectorAccessClass_ok (kind : Exception) (el : BitVec 2) (s : State)
    (hKind : (kind = .Exception_SVEAccessTrap ∨ kind = .Exception_SMEAccessTrap))
    (hInstr : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ ec, Keeps (AArch64_ExceptionClass kind el) s (ec, 1#1) := by
  have hMode := usingAArch32_run s hRW h64
  rcases hKind with rfl | rfl
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) hInstr
    refine ⟨25, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]
  · obtain ⟨t, ht, htRegs, htMem, htTags, htEvents⟩ :=
      thisInstrLength_keeps (bumpState 672 (bumpState 671 s)) hInstr
    refine ⟨29, t, ?_, htRegs, htMem, htTags, htEvents⟩
    simp [AArch64_ExceptionClass, hMode, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, ht, assert, PreSail.assert]

private theorem vectorAccessHead_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hKind : (rec.exceptype = .Exception_SVEAccessTrap ∨ rec.exceptype = .Exception_SMEAccessTrap))
    (hInstr : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hTarget : el ≠ EL0)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ReportRun (repHead rec el) s := by
  obtain ⟨ec, v, hClass, hRegs, _, _, _⟩ :=
    vectorAccessClass_ok rec.exceptype el (bumpState 681 (bumpState 680 s)) hKind hInstr hRW h64
  have hFeatures : v.regs.FeatureImpl = s.regs.FeatureImpl := congrArg Regs.FeatureImpl hRegs
  unfold ReportRun
  simp only [repHead, bind, EStateM.bind, occLabel_run, PreSail.undefined_int_at,
    PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get, get, getThe, MonadStateOf.get,
        pure_apply, hClass]
  obtain ⟨t, ht, hf, hp⟩ := esrSet_ok el _ v hTarget
  exact ⟨t, ht, hf.trans hFeatures, hp.trans (congrArg Regs.PSTATE hRegs)⟩

private theorem vectorAccessReport_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hKind : (rec.exceptype = .Exception_SVEAccessTrap ∨ rec.exceptype = .Exception_SMEAccessTrap))
    (hInstr : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hEL : s.regs.PSTATE.EL = EL0) (hTarget : el ≠ EL0)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hRme : featureAt s.regs .FEAT_RME = false) (hPfar : featureAt s.regs .FEAT_PFAR = false)
    (no32 : noAArch32Above s.regs) (hPa : rec.pavalid = false) :
    ∃ t, AArch64_ReportException rec el s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl := by
  rw [report_split]
  have hRun : ReportRun (repHead rec el >>= fun _ => repTail rec el) s := by
    refine composeReportRun (vectorAccessHead_ok rec el s hKind hInstr hTarget hRW h64) fun t
        features pstate => ?_
    exact repTail_ok rec el t hTarget (by rw [pstate, hEL]) hPa
      (by simpa only [noAArch32Above, featureAt, features] using no32)
      (by simpa only [featureAt, features] using hRme)
      (by simpa only [featureAt, features] using hPfar)
  obtain ⟨t, hr, hf, _⟩ := hRun
  exact ⟨t, hr, hf⟩


/-- Actual entry for an EL0 SVE or SME access trap. -/
theorem takeVectorAccessException_el0_taken (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec
    64)
    (off : Int) (s : State) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (el0 : s.regs.PSTATE.EL = EL0) (cfg : EntryLivenessConfig s.regs)
    (recKind : (rec.exceptype = .Exception_SVEAccessTrap ∨ rec.exceptype =
        .Exception_SMEAccessTrap)) (recInstrLength : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (recNoPa : rec.pavalid = false) :
    ∃ t, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨aa64, noAa32El0, noAa32Above, noSme, noRme, noPfar, noBrbe, noGcs, vectorLengths⟩ := cfg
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
  have us := (sve_controls el s2 u hSVE).trans (congrArg controls same)
  obtain ⟨uFeat, _, _⟩ := by simpa only [controls, Prod.mk.injEq] using us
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
  have ws : controls w.regs = controls s.regs := (congrArg controls wu).trans us
  obtain ⟨wF, _, wIns⟩ := by simpa only [controls, Prod.mk.injEq] using ws
  have wBrbe : featureAt w.regs .FEAT_BRBE = false := by simpa only [featureAt, wF] using noBrbe
  have wRme : featureAt w.regs .FEAT_RME = false := by simpa only [featureAt, wF] using noRme
  have wPfar : featureAt w.regs .FEAT_PFAR = false := by simpa only [featureAt, wF] using noPfar
  obtain ⟨x, hPre, _⟩ := seg4pre_brbe_off el rec ret (off + 1024) w wBrbe (by
    intro reports
    exact vectorAccessReport_ok rec el w recKind (wIns ▸ recInstrLength) (wu ▸ uEL) eNe (wu ▸ uRW)
        (wu ▸ u64)
      wRme wPfar (wu ▸ uNo32) recNoPa)
  have xs := (report_controls el eNe rec ret (off + 1024) w x hPre).trans ws
  obtain ⟨xF, xS, _⟩ := by simpa only [controls, Prod.mk.injEq] using xs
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
  have unadjusted (nv2 : Bool) : entryExc el rec nv2 = rec := by
    rcases recKind with h | h <;> simp (config := {decide := true}) [entryExc, h, Bool.and_false]
  rw [unadjusted, seg4_split]
  simp only [bind, EStateM.bind, hPre, hEnd]


end IsaWitness.Std.Exception
end
