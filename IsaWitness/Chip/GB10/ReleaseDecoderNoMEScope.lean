/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveCntdRelease
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ReleaseDecodeNoME
public import IsaWitness.Chip.GB10.ReleaseBttCatalogue
public import IsaWitness.Chip.GB10.SysCacheReleaseNoME
import all IsaWitness.Chip.GB10.ReleaseBttCatalogue
import all IsaWitness.Chip.GB10.ExclusiveMemoryLiveness
import all IsaWitness.Chip.GB10.SystemDecodeLiveness
import all IsaWitness.Chip.GB10.SystemAliasBtt
import all IsaWitness.Chip.GB10.SystemExceptionBtt
import all IsaWitness.Chip.GB10.SvcLiveness
import all IsaWitness.Chip.GB10.PacHintLiveness
import all IsaWitness.Chip.GB10.PacAuthKeyLiveness
import all IsaWitness.Chip.GB10.HintDecodeLiveness
import all IsaWitness.Chip.GB10.HintWaitLiveness
import all IsaWitness.Chip.GB10.MsrImmediateLiveness
import all IsaWitness.Chip.GB10.MsrImmediateRetryLiveness
import all IsaWitness.Chip.GB10.MrsRegisterReleaseNoME
import all IsaWitness.Chip.GB10.MsrRegisterReleaseNoME
import all IsaWitness.Chip.GB10.MrsReadClassifierContext
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Chip.GB10.SysSelectorPartition
import all IsaWitness.Chip.GB10.SysDefaultNoME
import all IsaWitness.Chip.GB10.SysRctxNoME
import all IsaWitness.Chip.GB10.SysGcsNoME
import all IsaWitness.Chip.GB10.SysCacheReleaseNoME
import all IsaWitness.Chip.GB10.SysCacheDispatchNoME
import IsaWitness.Std.UserView.Decode.Forms.Internal.HintWfeNoME
import IsaWitness.Std.UserView.Decode.Forms.Internal.HintWfiNoME
import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeWrapper
import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeWrapper
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SysInstructionKeys
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SysUndefinedKeys
import all IsaWitness.Std.UserView.Decode.Forms.Internal.HintAliasRetry
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.Forms.System.Immediate

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.System IsaWitness.Std.Forms.Branch
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Chip
namespace IsaWitness.Chip.GB10
open CacheMaintenance
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

private theorem pacProgram_noModelError {form : Form} (s : State) (keyA : Bool) (mode : PacHint.Mode)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (ns : NonSecureCycle s.regs) :
    let after := {s with regs := Register.SEE.set form.seeIndex s.regs}
    NoME (PacHint.program keyA mode).run after ∧ NoSee ((PacHint.program keyA mode).run after) := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have chip : MatchesChipCensus gb10 after.regs := by
    obtain ⟨core, m, imp, pa, pmu, debug, zero⟩ := shape.hardware
    exact ⟨core, m, imp, pa, pmu, debug, zero⟩
  have afterShape : VheWitnessShape after := ⟨chip, shape.hcr, shape.tcr, shape.sctlr, shape.mair, shape.scr⟩
  have auth := gb10_authKey_vhe_outcome keyA (PacHint.target mode after.regs)
    (PacHint.modifier mode after.regs) after user (show haltedAt s.regs = false from haltedAt_of_off off)
    (catchQuiet_of_off s s off (same_refl' s))
    (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) afterShape t1sz ns
  have feat : featureAt after.regs .FEAT_PAuth = true :=
    featureAt_of_commonFeature (matchesChip_of_full afterShape.hardware.full)
      (show gb10.commonFeature .FEAT_PAuth = some true from by decide)
  change NoME (PacHint.program keyA mode).run after ∧ NoSee ((PacHint.program keyA mode).run after)
  refine outcomes_of_eq (PacHint.execute_run keyA mode after user.el0).symm ?_
  obtain ⟨t, normal | taken⟩ := pacExecute_outcomes keyA mode after user.el0 feat auth
  · exact ⟨noME_of_ok normal, by rw [normal]; trivial⟩
  · refine ⟨noME_iff.2 ?_, by rw [taken]; rfl⟩
    intro err final failed
    rw [taken] at failed
    cases failed
    exact ⟨_, rfl⟩

private theorem compatibleBranch_taken (x : BTI.Fields) (s : State)
    (ready : UserReady BTI.form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
    TakenBtiEdge {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs} := by
  let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
  let u := {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs}
  have user : Debug.UserCtx u := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have quiet : CatchQuiet u := by
    have source := catchQuiet_of_off s s off ⟨rfl, rfl, rfl, rfl⟩
    unfold CatchQuiet at *
    exact source
  have latch : ThisInstrA64 u.regs :=
    thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have chip : MatchesChipFull gb10 u.regs := matched
  have halted : haltedAt s.regs = false := haltedAt_of_off off
  apply (takenBtiEdge_iff u).2
  intro _ _
  obtain ⟨finish, actual⟩ := gb10_branchTargetException_taken (pcBits u) u user
    halted quiet latch chip
  exact ⟨.Error_ExceptionTaken (), finish, actual, rfl⟩

private theorem hintCall_outcomes (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∀ op, Hint.kind x.CRm x.op2 = .call op →
    NoME (execute_aarch64_instrs_system_hints op)
      (bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}) ∧
      NoSee (execute_aarch64_instrs_system_hints op
        (bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs})) := by
  let t := hintRetryState s
  change ∀ op, Hint.kind x.CRm x.op2 = .call op →
    NoME (execute_aarch64_instrs_system_hints op) t ∧ NoSee (execute_aarch64_instrs_system_hints op t)
  have configuration : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ [4018]
  have user : Debug.UserCtx t := by
    obtain ⟨el, nrw, upper, sec, lower, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el, nrw, upper, sec, lower, pmu⟩
  have running : haltedAt t.regs = false := haltedAt_of_off (s := s) off
  have quiet : CatchQuiet t := by
    have ordinary := catchQuiet_of_off s s off ⟨rfl, rfl, rfl, rfl⟩
    unfold CatchQuiet at *
    exact ordinary
  have before := thisInstrA64_iff.mp encoding
  have after : t.regs.__ThisInstrEnc = s.regs.__ThisInstrEnc := rfl
  have latch : ThisInstrA64 t.regs := thisInstrA64_iff.mpr (by rw [after]; exact before)
  have chip : MatchesChipFull gb10 t.regs := matched
  have noTwed : featureAt t.regs .FEAT_TWED = false :=
    featureAt_of_commonFeature (matchesChip_of_full chip) (by decide)
  intro op selected
  rcases hint_call_kind selected with rfl | rfl | rfl
  · exact hintWfe_noME _ t configuration noTwed
      (gb10_waitTrapEdge true t configuration user running quiet latch chip)
  · exact hintWfi_noME _ t configuration (gb10_no_tme chip)
      (gb10_waitTrapEdge false t configuration user running quiet latch chip)
  · exact sevlLeaf_noME t

private theorem msrImmediateBody_outcomes (x : MsrImmediate.Fields) (s : State)
    (ready : UserReady MsrImmediate.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let after := {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs}
    let action : SailM Unit := do __ArmCertEndOfDecode (); MsrImmediate.body x
    NoME action after ∧ NoSee (action after) := by
  let after : State := {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have halted : haltedAt after.regs = false :=
    (show haltedAt s.regs = false from haltedAt_of_off off)
  have quiet : CatchQuiet after := catchQuiet_of_off s s off (same_refl' s)
  have latch : ThisInstrA64 after.regs := (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding))
  have checked := msrImmediateBody_checked x after user halted quiet latch matched
  exact eodBind_noME after (ReadyBtiStep.preparedConfig ready _ [])
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched) _
      ⟨checked.1, checked.2.1⟩

open Forms.System.Svc in
private theorem supervisorCall_taken (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (ns : NonSecureCycle s.regs) :
    let after := {s with regs := Register.SEE.set Svc.form.seeIndex s.regs}
    ∃ final, execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16 after =
      .error (.User (.Error_ExceptionTaken ())) final := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have halted : haltedAt after.regs = false :=
    (show haltedAt s.regs = false from haltedAt_of_off off)
  have quiet : CatchQuiet after := catchQuiet_of_off s s off (same_refl' s)
  have latch : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  exact svc_execute_taken x.imm16 after user halted quiet latch matched ns off.mdscr.1

private theorem msrImmediateRetry_noModelError {real : Type} [SailReal real]
    (x : MsrImmediate.Fields) (s : State) (ready : UserReady MsrImmediate.form s) (off : Debug.Off s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) (alias : String)
    (selected : MsrImmediate.routingError x = some alias) :
    NoME (ExecuteA64 (real := real) (MsrImmediate.encode x))
      {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs} := by
  let retry : State := {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs}
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (MsrImmediate.encode x) : SailM Unit) s =
      .error (.User (.Error_See alias)) retry := by
    rw [MsrImmediate.decode_eq real x _ s ready]
    simp only [MsrImmediate.routedBody, selected]
    rfl
  have actual := decodeExecute_eq_of_see (MsrImmediate.encode x) s retry off alias dispatch
  apply noME_iff.2
  intro err final failed
  exact noME_iff.1 (gb10_msrImmediate_decodeOutcomes (real := real) x s ready off latch matched).1
    err final (actual.trans failed)

private def registerNoMEReady (s : State) : Prop := CycleExecReady s ∧ VheWitnessShape s

private def systemNoMEReady (x : Sys.Fields) (s : State) : Prop :=
  registerNoMEReady s ∧ Gb10ScrGcsEnRes0 s ∧
    ((x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys →
      let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs) ∧
        Register.__tlb_enabled.get s.regs = false ∧ SysCacheReleaseBacking x after)

private theorem sysExecute_noModelError (x : Sys.Fields) (s : State)
    (latch : ThisInstrA64 s.regs) (ready : systemNoMEReady x s) :
    let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
    NoME (Sys.execute x) after ∧ NoSee (Sys.execute x after) := by
  obtain ⟨⟨phase, shape⟩, gcs, cache⟩ := ready
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have ph := cycleExecReady_see s Sys.form.seeIndex phase
  have enc : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have cfg := vheShape_sysSee s shape
  by_cases allocated : (x.op1, x.crn, x.crm, x.op2) ∈ sysAllocatedKeys
  · rcases gb10_sys_allocated_cases allocated with undefined | rctx | guarded | maintenance
    · exact sysUndefinedRaw x after undefined ph
    · exact ⟨rctxRawOfKey x after rctx ph enc cfg, (sysRctx_execute x after rctx ph enc cfg).2.1⟩
    · have off : Gb10ScrGcsEnRes0 after := (gb10ScrGcsEnRes0_iff _).2 ((gb10ScrGcsEnRes0_iff s).1 gcs)
      exact ⟨gcsRawOfKey x after guarded ph enc cfg off, (sysGcs_execute x after guarded ph enc cfg off).2.1⟩
    · obtain ⟨kernel, tlb, backing⟩ := cache maintenance
      have faults := cacheFaultsAtSysSee s shape phase kernel tlb
      have tags := cacheTagsAtSysSee s shape phase kernel tlb
      exact ⟨executeNoMEOfSelectedOperations x after maintenance ph enc cfg
          (cacheSelectedBacking x after ph enc cfg faults tags backing),
        (executeOfOperations x after maintenance ph enc cfg
          (operationsOfTranslation _ after ph enc cfg ⟨faults, tags⟩)).2.1⟩
  · exact sysUnallocatedRaw x after allocated ph cfg

private theorem gb10SystemRegisterNoMEScope :
    SystemRegisterNoMEScope (fun s => MatchesChipFull gb10 s.regs) registerNoMEReady systemNoMEReady where
  read x s _ _ latch _ cfg := by
    obtain ⟨phase, shape⟩ := cfg
    let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
    have measured := mrsVheSee s shape
    have afterPhase := cycleExecReady_see s Mrs.form.seeIndex phase
    have context := gb10_mrs_classifier_context after afterPhase
      (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)) measured
    have fgt : featureAt after.regs .FEAT_FGT = true :=
      featureAt_of_commonFeature (matchesChip_of_full measured.hardware.full) (by decide)
    have user := ((cycleExecReady_iff after).1 afterPhase).1.user
    have checked := mrs_execute_el0UserOK x after context fgt user.noAArch32Above user.aa64el0
    exact ⟨noME_of_el0UserOK checked, noSee_of_el0UserOK checked⟩
  write x s ready _ latch _ cfg := by
    obtain ⟨phase, shape⟩ := cfg
    let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
    have current := cycleExecReady_see s Msr.form.seeIndex phase
    have encoding : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
    have atAfter := seeShape s Msr.form.seeIndex shape
    have user : Debug.UserCtx after := by
      obtain ⟨el, width, upper, security, aa64, pmu⟩ := Debug.UserCtx.of_ready ready
      exact ⟨el, width, upper, security, aa64, pmu⟩
    have fgt : featureAt after.regs .FEAT_FGT = true :=
      featureAt_of_commonFeature (matchesChip_of_full atAfter.hardware.full) (by decide)
    have checked := msr_execute_el0UserOK x after (writeContext x after current encoding atAfter) user fgt
    exact ⟨noME_of_el0UserOK checked, noSee_of_el0UserOK checked⟩
  maintenance := fun x s _ _ latch _ cfg => sysExecute_noModelError x s latch cfg

private theorem gb10ReleaseDecoderNoMEScope :
    ReleaseDecoderNoMEScope (fun s => MatchesChipFull gb10 s.regs)
      (fun s => VheWitnessShape s ∧ vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs) ∧ NonSecureCycle s.regs)
      registerNoMEReady systemNoMEReady ExclusiveLoadRelease ExclusiveStoreRelease where
  exclusive := {
    load := fun s cut rn rt acquire dsz width regs ready off latch matched backing =>
      (exclusiveLoadBody s cut rn rt acquire dsz width regs ready off latch matched backing).1
    store := fun s cut rn rs rt release rnUnknown rtUnknown dsz width regs ready off latch matched backing =>
      (exclusiveStoreBody s cut rn rs rt release rnUnknown rtUnknown dsz width regs ready off latch matched backing).1 }
  systemException := {
    breakpoint := fun x s ready off latch matched => brkLeaf_noME x s ready off latch matched
    supervisorCall := supervisorCall_taken }
  systemAlias := {
    compatibleBranch := compatibleBranch_taken
    hintCall := hintCall_outcomes
    hintRetry := fun real _ x s ready off encoding auth name selected =>
      hintPac_retry (real := real) x s ⟨⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
        ready.implementationParameters⟩, Debug.UserCtx.of_ready ready, haltedAt_of_off (s := s) off,
        catchQuiet_of_off s s off ⟨rfl, rfl, rfl, rfl⟩, encoding, auth.1, auth.2.1, auth.2.2⟩ name selected
    msrImmediateBody := msrImmediateBody_outcomes
    msrImmediateRetry := fun real _ => msrImmediateRetry_noModelError (real := real)
    authenticate := fun s keyA mode ready off latch auth =>
      (pacProgram_noModelError s keyA mode ready off latch auth.1 auth.2.1 auth.2.2).1 }
  cntd := @gb10_cntd_noME
  systemRegister := gb10SystemRegisterNoMEScope

/-- GB10 supplies the named architectural inputs for the standard raw NoME catalogue. -/
def gb10ReleaseNoMEBranchForms : List (BranchDecodeForm (fun s => MatchesChipFull gb10 s.regs)) :=
  releaseNoMEBranchForms gb10ReleaseBranchScope registerNoMEReady systemNoMEReady

theorem gb10ReleaseNoMEBranchForms_forms :
    gb10ReleaseNoMEBranchForms.map (·.form) = gb10BranchDecodeForms :=
  releaseNoMEBranchForms_forms gb10ReleaseBranchScope

theorem gb10_releaseSelectedDecode_noModelError {real : Type} [SailReal real] [SailReal.Laws real]
    (s : State) (off : Debug.Off s) (latch : ThisInstrA64 s.regs)
    (selected : branchDecodeSelected gb10ReleaseNoMEBranchForms s) :
    NoME (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)) s :=
  (releaseDecodeNoMEEvidence gb10ReleaseBranchScope gb10ReleaseDecoderNoMEScope).2 real s off latch selected

end IsaWitness.Chip.GB10
end
