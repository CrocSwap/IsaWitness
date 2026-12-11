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
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
import all IsaWitness.Std.Cycle.Proof.EntryLivenessSveSmeKinds
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3Interrupt
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapEntry
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

/-!
# S3: system access trap class 0x14 (`Exception_SystemRegister128Trap`)

`AArch64_SystemAccessTrap target 20` is the EL0 outcome of the IMPLEMENTATION DEFINED 128-bit system-register and
system-instruction accessors (`S3_op1_Cn_Cm_op2_SysRegRead128/Write128`, `S1_op1_Cn_Cm_op2_SysOpsWrite128`) when
`SCTLR2_EL1.EnIDCP128` is clear. The existing chain (`systemTrapClasses_handoff` … `ps_systemAccessTrap`) covers
classes 0, 7 and 24; this module adds class 20 without editing it, following `EntryLivenessSveSmeKinds` /
`S3ExcCallsSveSme`:

1. `takeException_el0_taken_sysReg128`: entry liveness for an `Exception_SystemRegister128Trap` record;
2. `systemTrap128_handoff`: the class-20 syndrome (live instruction word, no PA) hands off to `AArch64_TakeException`;
3. `systemAccessTrap128_call_from_s`, `systemAccessTrap128_runOK2`, `ps_systemAccessTrap128`: the S3 call
   obligation, in the shapes of their class 0/7/24 counterparts.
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

private theorem exceptionClass_sysReg128_ok (el : BitVec 2) (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hEnc : s.regs.«__ThisInstrEnc» ≠ .__T16) :
    ∃ ec, Keeps (AArch64_ExceptionClass .Exception_SystemRegister128Trap el) s (ec, 1#1) := by
  have hMode := usingAArch32_run s hRW h64
  have hLen : ThisInstrLength () (bumpState 672 (bumpState 671 s)) = .ok 32 (bumpState 672 (bumpState 671 s)) := by
    unfold ThisInstrLength
    have hNe : (s.regs.«__ThisInstrEnc» == __InstrEnc.__T16) = false := by cases h : s.regs.«__ThisInstrEnc» <;> first | rfl | exact (hEnc h).elim
    simp [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, bumpState, hNe]
  refine ⟨20, bumpState 672 (bumpState 671 s), ?_, rfl, rfl, rfl, rfl⟩
  simp [AArch64_ExceptionClass, hMode, hLen, bind, EStateM.bind, occLabel_run,
    PreSail.undefined_int_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get,
    get, getThe, MonadStateOf.get, pure_apply, assert, PreSail.assert]

private theorem repHead_sysReg128_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hKind : rec.exceptype = .Exception_SystemRegister128Trap) (hTarget : el ≠ EL0)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hEnc : s.regs.«__ThisInstrEnc» ≠ .__T16) :
    ReportRun (repHead rec el) s := by
  obtain ⟨ec, v, hClass, hRegs, _, _, _⟩ :=
    exceptionClass_sysReg128_ok el (bumpState 681 (bumpState 680 s)) hRW h64 hEnc
  rw [← hKind] at hClass
  have hFeatures : v.regs.FeatureImpl = s.regs.FeatureImpl := congrArg Regs.FeatureImpl hRegs
  unfold ReportRun
  simp only [repHead, bind, EStateM.bind, occLabel_run, PreSail.undefined_int_at,
    PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get, get, getThe, MonadStateOf.get, pure_apply, hClass]
  obtain ⟨t, ht, hf, hp⟩ := esrSet_ok el _ v hTarget
  exact ⟨t, ht, hf.trans hFeatures, hp.trans (congrArg Regs.PSTATE hRegs)⟩

private theorem reportException_sysReg128_ok (rec : ExceptionRecord) (el : BitVec 2) (s : State)
    (hKind : rec.exceptype = .Exception_SystemRegister128Trap)
    (hEL : s.regs.PSTATE.EL = EL0) (hTarget : el ≠ EL0)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hEnc : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hRme : featureAt s.regs .FEAT_RME = false) (hPfar : featureAt s.regs .FEAT_PFAR = false)
    (no32 : noAArch32Above s.regs) (hPa : rec.pavalid = false) :
    ∃ t, AArch64_ReportException rec el s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl := by
  rw [report_split]
  have hRun : ReportRun (repHead rec el >>= fun _ => repTail rec el) s := by
    refine composeReportRun (repHead_sysReg128_ok rec el s hKind hTarget hRW h64 hEnc) fun t features pstate => ?_
    exact repTail_ok rec el t hTarget (by rw [pstate, hEL]) hPa
      (by simpa only [noAArch32Above, featureAt, features] using no32)
      (by simpa only [featureAt, features] using hRme)
      (by simpa only [featureAt, features] using hPfar)
  obtain ⟨t, hr, hf, _⟩ := hRun
  exact ⟨t, hr, hf⟩

private theorem entryRecord_sysReg128 (el : BitVec 2) (rec : ExceptionRecord)
    (hKind : rec.exceptype = .Exception_SystemRegister128Trap) (nv2 : Bool) :
    entryExc el rec nv2 = rec := by
  simp (config := {decide := true}) [entryExc, hKind, Bool.and_false]

public section

/-- **Entry liveness for the 128-bit system-register trap.** From A64 EL0 (`__ThisInstrEnc ≠ __T16`),
`AArch64_TakeException` with an `Exception_SystemRegister128Trap` record (no PA) to a valid target terminates in
`Error_ExceptionTaken ()`. -/
theorem takeException_el0_taken_sysReg128 (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (el0 : s.regs.PSTATE.EL = EL0) (cfg : EntryLivenessConfig s.regs)
    (hEnc : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (recKind : rec.exceptype = .Exception_SystemRegister128Trap)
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
    reportException_sysReg128_ok rec el w recKind (wu ▸ uEL) eNe (wu ▸ uRW) (wu ▸ u64) wEnc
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
  rw [entryRecord_sysReg128 el rec recKind, seg4_split]
  simp only [bind, EStateM.bind, hPre, hEnd]

end

end IsaWitness.Std.Exception

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof

private theorem trap128Syndrome_keeps (word : BitVec 32) (s : State) :
    ∃ record, Keeps (AArch64_SystemAccessTrapSyndrome word 20) s record ∧
      record.exceptype = .Exception_SystemRegister128Trap ∧ record.pavalid = false := by
  let t := bumpState 2414 s
  have report : ∃ record : ExceptionRecord,
      Keeps (ExceptionSyndrome .Exception_SystemRegister128Trap) t record ∧
      record.exceptype = .Exception_SystemRegister128Trap ∧ record.pavalid = false :=
    ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨record, produced, kind, noPa⟩ := report
  have drawn : ∃ discarded, (do let l ← PreSail.occLabel 2414; undefined_ExceptionRecord l () : SailM ExceptionRecord) s =
      .ok discarded t := ⟨_, rfl⟩
  obtain ⟨_, exactDraw⟩ := drawn
  obtain ⟨before, selected, same⟩ := produced
  have wordRead : ThisInstr () before = .ok (Register.«__ThisInstr».get before.regs) before := rfl
  let instr := Register.«__ThisInstr».get before.regs
  let bits := Sail.BitVec.updateSubrange record.syndrome 21 20 (Sail.BitVec.extractLsb instr 20 19)
  let bits := Sail.BitVec.updateSubrange bits 19 17 (Sail.BitVec.extractLsb instr 7 5)
  let bits := Sail.BitVec.updateSubrange bits 16 14 (Sail.BitVec.extractLsb instr 18 16)
  let bits := Sail.BitVec.updateSubrange bits 13 10 (Sail.BitVec.extractLsb instr 15 12)
  let bits := Sail.BitVec.updateSubrange bits 9 6 (Sail.BitVec.extractLsb instr 4 1)
  let bits := Sail.BitVec.updateSubrange bits 4 1 (Sail.BitVec.extractLsb instr 11 8)
  let bits := BitVec.update bits 0 (Bit (BitVec.setWidth 1 (BitVec.join1 [BitVec.access instr 21])))
  let report : ExceptionRecord := { record with syndrome := bits }
  have ran : AArch64_SystemAccessTrapSyndrome word 20 s = .ok report before := by
    unfold AArch64_SystemAccessTrapSyndrome
    simp only [Regime.bind_okS exactDraw, Regime.bind_okS selected, Regime.bind_okS wordRead]
    rfl
  exact ⟨report, ⟨before, ran, same.1, same.2.1, same.2.2.1, same.2.2.2⟩, kind, noPa⟩

public section

/-- System access trap class 0x14 (128-bit system register or instruction) forms its report from the live
instruction word and hands off to `AArch64_TakeException` at the faulting PC. -/
theorem systemTrap128_handoff (target : BitVec 2) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : haveEL s.regs target = true) :
    Lead (AArch64_SystemAccessTrap target 20) s (fun next => ∃ record,
      record.exceptype = .Exception_SystemRegister128Trap ∧ record.pavalid = false ∧
      next = AArch64_TakeException target record s.regs._PC 0) := by
  have gate : (do
    if ((← do (pure ((← do (HaveEL target)) && ((target != EL0) : Bool)))) : Bool)
    then do
      let p ← readReg Register.PSTATE
      pure (BitVec.toNat target ≥b BitVec.toNat p.EL)
    else pure false : SailM Bool) s = .ok true s := by
    have level := IsaWitness.Std.Regime.haveEL_run target s
    rw [available] at level
    have nonzero : (target != EL0) = true := by simpa using upper
    have lower : (BitVec.toNat target ≥b BitVec.toNat EL0) = true := by
      change decide (target.toNat ≥ 0) = true
      simp
    simp only [bind, EStateM.bind, pure, EStateM.pure, level, nonzero,
      Bool.and_self, ↓reduceIte, PreSail.readReg_apply, pstate_get, el0, lower]
  unfold AArch64_SystemAccessTrap
  refine lead_bindv ⟨s, gate, rfl, rfl, rfl, rfl⟩ fun t same => ?_
  have passed : ArmFull.assert true "sail-inputs/03-v8_base.sail:33923.86-33923.87" t = .ok () t := rfl
  refine lr_keep same ⟨t, passed, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  refine lr (x := ThisInstrAddr 64) stable (pcQuery s) fun v afterPC => ?_
  refine lr (x := ThisInstr ()) afterPC (wordQuery s) fun u stable => ?_
  obtain ⟨record, produced, kind, noPa⟩ := trap128Syndrome_keeps (Register.«__ThisInstr».get s.regs) u
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) 20) (v := record)
    stable produced fun before _ => ?_
  let action : SailM Unit := AArch64_TakeException target record s.regs._PC 0
  change Lead action before _
  exact lead_refl action before _ ⟨record, kind, noPa, rfl⟩

end

end IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Translate.Proof

private theorem taken128_of_handoff_edscr
    (s before : State) (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16)
    (same : Drive.Same s before)
    (hLevels : el = 1#2 ∨ el = 2#2)
    (hEl2 : el = 2#2 → (el2Enabled s).1 = true)
    (hKind : rec.exceptype = .Exception_SystemRegister128Trap)
    (hNoPa : rec.pavalid = false) :
    ∃ t, AArch64_TakeException el rec ret off before = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Iesb.Receipt Iesb.entrySub el rec ret off s t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  have hCtx : Iesb.EntryCtx el before :=
    exceptionEntry_ctx_of_halted s before same hExec.1.user (haltedAt_of_off hExec.1.off)
      hSync.1.2.2.2.2.1 hSync.2.1 el hLevels hEl2
  have hQuiet : CatchQuiet before := catchQuiet_of_off s before hExec.1.off same
  have hEl0 : before.regs.PSTATE.EL = EL0 := by rw [same.1]; exact hExec.1.user.el0
  have hCfgB : EntryLivenessConfig before.regs := same.1 ▸ hSync.1
  have hEncB : before.regs.__ThisInstrEnc ≠ .__T16 := by rw [same.1]; exact hEnc
  obtain ⟨t, hTaken⟩ :=
    takeException_el0_taken_sysReg128 el rec ret off before hCtx hQuiet hEl0 hCfgB hEncB hKind hNoPa
  have hObs := (Iesb.takeException_observed el rec ret off before hCtx hQuiet).2
    (.Error_ExceptionTaken ()) t hTaken
  have hRec := hObs.2
  have hEp : CycleEpilogueReady t :=
    entry_epilogue_of_exec (cycleExecReady_of_same hExec same) hRec hLevels (fun h2 => by
      have hOn : (el2Enabled before).1 = true :=
        (el2Enabled_congr s before same.1 hExec.1.user.noAArch32Above.2.2).trans (hEl2 h2)
      exact ⟨(el2Enabled before).2, by rw [el2Enabled_run, hOn]⟩)
  have hEdscr : Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
    have hE := takeException_preserves_edscr el hCtx.el_ne0 rec ret off before t hCtx hQuiet hTaken
    rwa [same.1] at hE
  obtain ⟨hRecS, hOutS⟩ := transport_exc_call s before t el rec ret off hExec hLevels same
    (by rw [hKind]; rfl) hRec
  exact ⟨t, hTaken, hEp, hRecS, hOutS, hEdscr⟩

public section

/-- Transported `AArch64_SystemAccessTrap target 20` receipt (`s` → `t`) + `_EDSCR` preservation (class 0x14,
`Exception_SystemRegister128Trap`); as `systemAccessTrap_call_from_s` for classes 0, 7, 24. -/
theorem systemAccessTrap128_call_from_s (target : BitVec 2) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16)
    (hTarget : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled s).1 = true)) :
    ∃ (t : State) (rec : ExceptionRecord),
      AArch64_SystemAccessTrap target 20 s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      rec.exceptype = .Exception_SystemRegister128Trap ∧
      Exception.reportsFar rec.exceptype = false ∧
      Iesb.Receipt Iesb.entrySub target rec s.regs._PC 0 s t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  have hUpper : target ≠ EL0 := by rcases hTarget with rfl | ⟨rfl, _⟩ <;> decide
  have hAvail : haveEL s.regs target = true := by
    rcases hTarget with rfl | ⟨rfl, hOn⟩
    · rfl
    · exact el2Enabled_haveEL s hOn
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hRouted⟩ :=
    systemTrap128_handoff target s hExec.1.user.el0 hUpper hAvail
  have hLevels : target = 1#2 ∨ target = 2#2 := by
    rcases hTarget with rfl | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hEl2 : target = 2#2 → (el2Enabled s).1 = true := by
    intro h2; rcases hTarget with h1 | ⟨_, hOn⟩
    · rw [h1] at h2; cases h2
    · exact hOn
  obtain ⟨t, hTaken, hEp, hRec, hOut, hEdscr⟩ :=
    taken128_of_handoff_edscr s before target rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2 hKind hNoPa
  exact ⟨t, rec, hRouted.trans hTaken, hEp, hKind, by rw [hKind]; rfl, hRec, hOut, hEdscr⟩

/-- `AArch64_SystemAccessTrap target 20`: `RunOK2` call obligation (as `systemAccessTrap_runOK2`). -/
theorem systemAccessTrap128_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) (target : BitVec 2)
    (hTarget : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled u).1 = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_SystemAccessTrap target 20 u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  have hel : target = 1#2 ∨ target = 2#2 := hTarget.elim Or.inl (fun h2 => Or.inr h2.1)
  obtain ⟨tE, rec, hrun, hEp, _, hNoFar, hRec, _, hEdscr⟩ :=
    systemAccessTrap128_call_from_s target u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW h) hTarget
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 h hel hEp hNoFar hRec hEdscr)

/-- Exception-entry callee `AArch64_SystemAccessTrap target 20` (as `ps_systemAccessTrap`). -/
theorem ps_systemAccessTrap128 {W : Footprint} {sX : State} (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (target : BitVec 2)
    (hTarget : ∀ u, ExecInvW W sX u → target = 1#2 ∨ (target = 2#2 ∧ (Regime.el2Enabled u).1 = true)) :
    Ps W sX (AArch64_SystemAccessTrap target 20) :=
  fun u hu => systemAccessTrap128_runOK2 hW ha64 hu target (hTarget u hu)

end

end IsaWitness.Std.Cycle.Proof

