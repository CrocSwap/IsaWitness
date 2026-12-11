/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntryPostRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesbSuffix
import all IsaWitness.Std.Arch.Exception.Internal.EntryHeadRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntrySyncRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntrySveRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntryVectorRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntryReadRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.Arch.Exception.Internal.EntryCatchRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntrySErrorRuns
import all IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import all IsaWitness.Std.Arch.Exception.Internal.EntryVectorOffsetFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntrySpsrFrame
import all IsaWitness.Std.Arch.Exception.Internal.Trace
import all IsaWitness.Std.Arch.Exception.Internal.EntryPostPstate
import all IsaWitness.Std.Arch.Exception.Internal.RdFrames
import all IsaWitness.Std.Arch.Exception.Internal.EntryReportEl1Frame
import all IsaWitness.Std.Arch.Exception.Internal.EntryReportEl2Frame
import all IsaWitness.Std.Arch.Exception.Internal.EntryReportEl3Frame
import all IsaWitness.Std.Arch.Exception.Internal.EntrySaveFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntrySveFrame
import all IsaWitness.Std.Kit.Tools.ReadCongr

/-!
# Exception-entry liveness for `Exception_SVEAccessTrap` and `Exception_SMEAccessTrap`

Mirrors `EntryLivenessFetchKinds.lean` downstream without modifying upstream `EntryLiveness`
(which 200+ modules import): proves `reportException_sveSme_ok` and
`takeException_el0_taken_sveSme` for `Exception_SVEAccessTrap` (EC 0x19) and
`Exception_SMEAccessTrap` (EC 0x1D) generically (family-agnostic, no feature refutation).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.SimdAccess IsaWitness.Std.Mem IsaWitness.Std.Kit.StepRuntime
open IsaWitness.Std.Exception.Drive (Keeps)

namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

public section

private theorem exceptionClass_sveSme_ok (kind : Exception) (el : BitVec 2) (s : State)
    (hKind : kind = .Exception_SVEAccessTrap ∨ kind = .Exception_SMEAccessTrap ∨ kind = .Exception_LDST64BTrap)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hEnc : s.regs.«__ThisInstrEnc» ≠ .__T16) :
    ∃ ec, Keeps (AArch64_ExceptionClass kind el) s (ec, 1#1) := by
  have hMode := usingAArch32_run s hRW h64
  have hLen : ThisInstrLength () (bumpState 672 (bumpState 671 s)) = .ok 32 (bumpState 672 (bumpState 671 s)) := by
    unfold ThisInstrLength
    have hNe : (s.regs.«__ThisInstrEnc» == __InstrEnc.__T16) = false := by cases h : s.regs.«__ThisInstrEnc» <;> first | rfl | exact (hEnc h).elim
    simp [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, bumpState, hNe]
  rcases hKind with rfl | rfl | rfl
  · refine ⟨25, bumpState 672 (bumpState 671 s), ?_, rfl, rfl, rfl, rfl⟩
    simp [AArch64_ExceptionClass, hMode, hLen, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, assert, PreSail.assert]
  · refine ⟨29, bumpState 672 (bumpState 671 s), ?_, rfl, rfl, rfl, rfl⟩
    simp [AArch64_ExceptionClass, hMode, hLen, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, assert, PreSail.assert]
  · refine ⟨10, bumpState 672 (bumpState 671 s), ?_, rfl, rfl, rfl, rfl⟩
    simp [AArch64_ExceptionClass, hMode, hLen, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, assert, PreSail.assert]

private theorem repHead_sveSme_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hKind : rec.exceptype = .Exception_SVEAccessTrap ∨ rec.exceptype = .Exception_SMEAccessTrap ∨ rec.exceptype = .Exception_LDST64BTrap)
    (hTarget : el ≠ EL0)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hEnc : s.regs.«__ThisInstrEnc» ≠ .__T16) :
    ReportRun (repHead rec el) s := by
  obtain ⟨ec, v, hClass, hRegs, _, _, _⟩ :=
    exceptionClass_sveSme_ok rec.exceptype el (bumpState 681 (bumpState 680 s)) hKind hRW h64 hEnc
  have hFeatures : v.regs.FeatureImpl = s.regs.FeatureImpl := congrArg Regs.FeatureImpl hRegs
  unfold ReportRun
  simp only [repHead, bind, EStateM.bind, occLabel_run, PreSail.undefined_int_at,
    PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get, get, getThe, MonadStateOf.get, pure_apply, hClass]
  obtain ⟨t, ht, hf, hp⟩ := esrSet_ok el _ v hTarget
  exact ⟨t, ht, hf.trans hFeatures, hp.trans (congrArg Regs.PSTATE hRegs)⟩

theorem reportException_sveSme_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hKind : rec.exceptype = .Exception_SVEAccessTrap ∨ rec.exceptype = .Exception_SMEAccessTrap ∨ rec.exceptype = .Exception_LDST64BTrap)
    (hEL : s.regs.PSTATE.EL = EL0) (hTarget : el ≠ EL0)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hEnc : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hRme : featureAt s.regs .FEAT_RME = false) (hPfar : featureAt s.regs .FEAT_PFAR = false)
    (no32 : noAArch32Above s.regs) (hPa : rec.pavalid = false) :
    ∃ t, AArch64_ReportException rec el s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl := by
  rw [report_split]
  have hRun : ReportRun (repHead rec el >>= fun _ => repTail rec el) s := by
    refine composeReportRun (repHead_sveSme_ok rec el s hKind hTarget hRW h64 hEnc) fun t features pstate => ?_
    exact repTail_ok rec el t hTarget (by rw [pstate, hEL]) hPa
      (by simpa only [noAArch32Above, featureAt, features] using no32)
      (by simpa only [featureAt, features] using hRme)
      (by simpa only [featureAt, features] using hPfar)
  obtain ⟨t, hr, hf, _⟩ := hRun
  exact ⟨t, hr, hf⟩

private theorem entryRecord_sveSme (el : BitVec 2) (rec : ExceptionRecord)
    (hKind : rec.exceptype = .Exception_SVEAccessTrap ∨ rec.exceptype = .Exception_SMEAccessTrap ∨ rec.exceptype = .Exception_LDST64BTrap) (nv2 : Bool) :
    entryExc el rec nv2 = rec := by
  rcases hKind with h | h | h <;> simp (config := {decide := true}) [entryExc, h, Bool.and_false]

/-- **Entry liveness for SVE and SME access traps.** From A64 EL0 (`__ThisInstrEnc ≠ __T16`),
`AArch64_TakeException` with an `Exception_SVEAccessTrap` or `Exception_SMEAccessTrap` record
(no PA) to a valid target terminates in `Error_ExceptionTaken ()`. -/
theorem takeException_el0_taken_sveSme (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (el0 : s.regs.PSTATE.EL = EL0) (cfg : EntryLivenessConfig s.regs)
    (hEnc : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (recKind : rec.exceptype = .Exception_SVEAccessTrap ∨ rec.exceptype = .Exception_SMEAccessTrap ∨ rec.exceptype = .Exception_LDST64BTrap)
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
  have uEnc : u.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» := by
    have h1 := mz_sve el s2
    rw [hSVE] at h1
    have hnot : Loc.field .«__ThisInstrEnc» ∉ sveFp := by decide
    have haux : ∀ (l : Footprint) (r1 r2 : Regs), Loc.field .«__ThisInstrEnc» ∉ l →
        (l.restore r1 r2).«__ThisInstrEnc» = r2.«__ThisInstrEnc» := by
      intro l
      induction l with
      | nil => intro _ _ _; rfl
      | cons x xs ih =>
        intro r1 r2 hmem
        rw [Exception.restore_cons]
        have hx : x ≠ Loc.field .«__ThisInstrEnc» := fun eq => hmem (eq ▸ List.mem_cons_self)
        have hxs : Loc.field .«__ThisInstrEnc» ∉ xs := fun m => hmem (List.mem_cons_of_mem _ m)
        rw [ih r1 (x.copy r1 r2) hxs]
        cases x with
        | field f => cases f <;> first | rfl | exact (hx rfl).elim
        | _ => rfl
    have hget := congrArg (fun r : Regs => r.«__ThisInstrEnc») h1
    dsimp only [stateOf] at hget
    rw [haux sveFp default u.regs hnot, haux sveFp default s2.regs hnot] at hget
    exact hget.trans (congrArg Regs.«__ThisInstrEnc» same)
  have uEL : u.regs.PSTATE.EL = EL0 := by rw [uPS, same, el0]
  have uRW : u.regs.PSTATE.nRW = 0#1 := by rw [uPS, hA64]
  have u64 : featureAt u.regs .FEAT_AA64EL0 = true := by simpa only [featureAt, uFeat] using aa64
  have uNo0 : featureAt u.regs .FEAT_AA32EL0 = false := by simpa only [featureAt, uFeat] using noAa32El0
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
  obtain ⟨wF, _, _⟩ := by simpa only [controls, Prod.mk.injEq] using ws
  have wBrbe : featureAt w.regs .FEAT_BRBE = false := by simpa only [featureAt, wF] using noBrbe
  have wRme : featureAt w.regs .FEAT_RME = false := by simpa only [featureAt, wF] using noRme
  have wPfar : featureAt w.regs .FEAT_PFAR = false := by simpa only [featureAt, wF] using noPfar
  have wEnc : w.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [wu, uEnc]; exact hEnc
  obtain ⟨x, hPre, _⟩ := seg4pre_brbe_off el rec ret (off + 1024) w wBrbe (fun _ =>
    reportException_sveSme_ok rec el w recKind (wu ▸ uEL) eNe (wu ▸ uRW) (wu ▸ u64) wEnc
      wRme wPfar (wu ▸ uNo32) recNoPa)
  have xs := (report_controls el eNe rec ret (off + 1024) w x hPre).trans ws
  obtain ⟨xF, xS, _⟩ := by simpa only [controls, Prod.mk.injEq] using xs
  have xHave : haveEL x.regs el = true := by simpa only [haveEL, featureAt, xF] using anyEl.1
  have xGcs : featureAt x.regs .FEAT_GCS = false := by simpa only [featureAt, xF] using noGcs
  have xRme : featureAt x.regs .FEAT_RME = false := by simpa only [featureAt, xF] using noRme
  have x64 : featureAt x.regs .FEAT_AA64EL0 = true := by simpa only [featureAt, xF] using aa64
  have xNo32 : noAArch32Above x.regs := by simpa only [noAArch32Above, featureAt, xF] using noAa32Above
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
  change seg4 el (entryExc el rec (featureAt w.regs .FEAT_NV2)) ret off sync false (off + 1024) psr w = _
  rw [entryRecord_sveSme el rec recKind, seg4_split]
  simp only [bind, EStateM.bind, hPre, hEnd]

end

end IsaWitness.Std.Exception

