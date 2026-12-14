/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
import IsaWitness.ModelIface.Step.Agreement.Internal.FlagQueryAgreement

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.S3MemHelpers
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.Step.StepFacts]

private def debugReadFrame (s : State) := (s.regs, s.mem, s.tags, s.events)

source_success_projection_frame regime0_regs :
  (fun (_ : Unit) => TranslationRegime EL0) using (fun s : State => s.regs)

source_success_projection_frame haltingAllowed_frame :
  (fun (_ : Unit) => HaltingAllowed ()) using debugReadFrame

source_success_projection_frame sp_rmte :
  (fun (_ : Unit) => StatisticalProfilingEnabled ()) using debugReadFrame

source_success_projection_frame br_rmte :
  (fun (el : BitVec 2) => BranchRecordAllowed el) using debugReadFrame

theorem el0_scope_debug_pf {s : State} (u : Debug.UserCtx s) (off : Debug.Off s)
    (noRme : featureAt s.regs .FEAT_RME = false) (sec : security0 s.regs = .SS_NonSecure) :
    (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
        (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
      runVal (HaltOnBreakpointOrWatchpoint ()) s = some false := by
  obtain ⟨g, _, generated, _⟩ := generateNS s u.el0 u.noAArch32Above u.securityEncoding sec
  refine ⟨⟨g, by simp only [runVal, generated], .inr off.mdscr.2⟩, ?_⟩
  obtain ⟨b, t, allowed⟩ := haltingAllowed_ok s noRme u.noAArch32Above
    (fun h => absurd (u.el0.symm.trans h) (by decide))
  have frame := haltingAllowed_frame () s b t allowed
  have same : Drive.Same s t := ⟨congrArg Prod.fst frame, congrArg (·.2.1) frame,
    congrArg (·.2.2.1) frame, congrArg (·.2.2.2) frame⟩
  obtain ⟨w, answer, hde, _, _⟩ := off.noHalt.edscr
  obtain ⟨_, read, _⟩ := answer t same
  cases b <;> simp [HaltOnBreakpointOrWatchpoint, runVal, bind, EStateM.bind, allowed, read,
    hde, pure, EStateM.pure]

theorem alignmentEnforced_of_regime_pf {t : State} {reg : Regime}
    (hEL : t.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above t.regs)
    (hv1 : isV1Regime reg = true) (hReg : runVal (TranslationRegime EL0) t = some reg) :
    runVal (AlignmentEnforced ()) t =
      some (if reg == .Regime_EL20 then
        _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get t.regs) == 1#1
      else
        _get_SCTLR_EL1_Type_A (Register.SCTLR_EL1.get t.regs) == 1#1) := by
  have hRun : ∃ t', TranslationRegime EL0 t = .ok reg t' ∧ t'.regs = t.regs := by
    unfold runVal at hReg
    cases htr : TranslationRegime EL0 t with
    | error _ _ => simp [htr] at hReg
    | ok r t' =>
      simp [htr] at hReg; subst hReg
      exact ⟨t', rfl, regime0_regs () t r t' htr⟩
  obtain ⟨t', htr, hregs⟩ := hRun
  have hEL0 : (Register.PSTATE.get t.regs).EL = EL0 := hEL
  unfold runVal AlignmentEnforced
  simp only [PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure, hEL0, htr]
  cases reg <;> simp only [isV1Regime] at hv1
  all_goals try cases hv1
  · change some (_get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get t'.regs) == 1#1) = _
    rw [hregs]; rfl
  · dsimp only
    have hUsing : ∀ (s : State), s.regs = t'.regs →
        ELUsingAArch32 EL1 s = .ok false (elUsing EL1 s).2 := fun s hs => by
      have h32' : noAArch32Above s.regs := hs.symm ▸ hregs.symm ▸ h32
      rw [elUsing_run EL1 s (by decide), elUsing_false EL1 s h32' (by decide)]
    simp only [PreSail.occLabel, PreSail.undefined_bitvector_at, PreSail.chooseAt,
      bind, get, getThe, MonadStateOf.get, pure,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, EStateM.bind, EStateM.get, EStateM.pure]
    have hU1 : ELUsingAArch32 EL1
        { regs := t'.regs, choiceState := t'.choiceState,
          choiceOcc := t'.choiceOcc.insert 771 (t'.choiceOcc.getD 771 0 + 1), mem := t'.mem,
          tags := t'.tags, cycleCount := t'.cycleCount, sailOutput := t'.sailOutput,
          events := t'.events } =
        .ok false (elUsing EL1
        { regs := t'.regs, choiceState := t'.choiceState,
          choiceOcc := t'.choiceOcc.insert 771 (t'.choiceOcc.getD 771 0 + 1), mem := t'.mem,
          tags := t'.tags, cycleCount := t'.cycleCount, sailOutput := t'.sailOutput,
          events := t'.events }).2 := hUsing _ rfl
    rw [hU1]
    simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.get, EStateM.pure,
      elUsing_regs, hregs]
    rfl

private theorem monitorSet_frames (b : Bool) :
    Footprint.Frames [Loc.bBool .__ExclusiveMonitorSet] (Register.__ExclusiveMonitorSet.set b) := by
  intro r
  change (Loc.bBool .__ExclusiveMonitorSet).copy r (Register.__ExclusiveMonitorSet.set b r) = r
  cases r
  simp only [Loc.copy, Register.__ExclusiveMonitorSet, Regs.ref_Bool, Regs.mk.injEq, true_and,
    and_true]
  funext k
  by_cases hk : k = .__ExclusiveMonitorSet <;> simp [RegMap.set, hk]

private theorem monitorSet_copy_eq (k : Loc)
    (h : LocAlg.overlap k (.bBool .__ExclusiveMonitorSet) = false)
    (b : Bool) (r : Regs) : k.copy (Register.__ExclusiveMonitorSet.set b r) r = r :=
  LocAlg.frames_unchanged (monitorSet_frames b)
    (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact h) r

private theorem monitorSet_copy_eq_sym (k : Loc)
    (h : LocAlg.overlap k (.bBool .__ExclusiveMonitorSet) = false) (r : Regs) :
    k.copy r (Register.__ExclusiveMonitorSet.set true r) =
      Register.__ExclusiveMonitorSet.set true r :=
  LocAlg.agreeAt_symm (monitorSet_copy_eq k h true r)

theorem monitorSet_cfgAt_pf (s : State) (va : BitVec 64) :
    Translate.cfgAt {s with regs := Register.__ExclusiveMonitorSet.set true s.regs} va =
      Translate.cfgAt s va := by
  apply IsaWitness.Std.ArchFacts.cfgAtControlLocal
  intro k hk
  have hdis : ∀ x ∈ ArchFacts.translationControlLocs,
      LocAlg.overlap x (.bBool .__ExclusiveMonitorSet) = false := by decide
  exact monitorSet_copy_eq_sym k (hdis k hk) s.regs

private theorem same_restore_mon {s t' : State}
    (hsame : Drive.Same {s with regs := Register.__ExclusiveMonitorSet.set true s.regs} t') :
    let s' := {t' with regs :=
      Register.__ExclusiveMonitorSet.set (Register.__ExclusiveMonitorSet.get s.regs) t'.regs}
    Drive.Same s s' := by
  refine ⟨?_, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩
  have hr : t'.regs = Register.__ExclusiveMonitorSet.set true s.regs := hsame.1
  dsimp only
  rw [hr]
  cases s.regs
  simp only [Register.__ExclusiveMonitorSet, Regs.ref_Bool, Regs.mk.injEq, true_and, and_true]
  funext k
  by_cases hk : k = .__ExclusiveMonitorSet
  · subst hk; simp [RegMap.set]
  · simp [RegMap.set, hk]

theorem monitorSet_ready_pf {s : State} (h : CycleExecReady s) :
    CycleExecReady {s with regs := Register.__ExclusiveMonitorSet.set true s.regs} := by
  let t : State := {s with regs := Register.__ExclusiveMonitorSet.set true s.regs}
  have hSR := h.1
  have hNS := h.2
  have hEdscr : ∃ w, Debug.Answers (EDSCR_read ()) t w ∧ _get_EDSCR_Type_HDE w = 0#1 ∧
      _get_EDSCR_Type_TDA w = 0#1 ∧
      (_get_EDSCR_Type_STATUS w = 1#6 ∨ _get_EDSCR_Type_STATUS w = 2#6) := by
    obtain ⟨w, hans, h1, h2, h3⟩ := hSR.off.noHalt.edscr
    refine ⟨w, fun t' hsame => ?_, h1, h2, h3⟩
    have hs := same_restore_mon hsame
    obtain ⟨u, hu, _⟩ := hans _ hs
    simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu ⊢
    exact ⟨t', congrArg (fun v => EStateM.Result.ok v t') (EStateM.Result.ok.inj hu).1,
      rfl, rfl, rfl, rfl⟩
  have hEdeccr : Debug.Answers (EDECCR_read ()) t 0#32 := by
    intro t' hsame
    have hs := same_restore_mon hsame
    obtain ⟨u, hu, _⟩ := hSR.off.noHalt.edeccr _ hs
    simp only [EDECCR_read, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu ⊢
    exact ⟨t', congrArg (fun v => EStateM.Result.ok v t') (EStateM.Result.ok.inj hu).1,
      rfl, rfl, rfl, rfl⟩
  have hAgBr : ∀ (t' : State), Agree FlagQuery.branchReads
      (Register.__ExclusiveMonitorSet.set (Register.__ExclusiveMonitorSet.get s.regs) t'.regs)
      t'.regs := by
    intro t' k hk
    have hdis : ∀ x ∈ FlagQuery.branchReads,
        LocAlg.overlap x (.bBool .__ExclusiveMonitorSet) = false := by decide
    exact monitorSet_copy_eq k (hdis k hk) _ t'.regs
  have hSpe : Debug.Answers (StatisticalProfilingEnabled ()) t false := by
    intro t' hsame
    let s' := {t' with regs :=
      Register.__ExclusiveMonitorSet.set (Register.__ExclusiveMonitorSet.get s.regs) t'.regs}
    have hs : Drive.Same s s' := same_restore_mon hsame
    obtain ⟨u, hu, _⟩ := hSR.off.speOff s' hs
    have hRel := actionRequires_run (FlagQuery.statisticalProfilingQuery ())
      (fun _ hl => hl) s' t' (hAgBr t') rfl
    rw [hu] at hRel
    cases ht' : StatisticalProfilingEnabled () t' with
    | error e st => rw [ht'] at hRel; exact hRel.elim
    | ok v st =>
      rw [ht'] at hRel
      rcases hRel with ⟨rfl, _, _⟩
      have hfr := sp_rmte () t' false st ht'
      exact ⟨st, ht', congrArg Prod.fst hfr, congrArg (·.2.1) hfr,
        congrArg (·.2.2.1) hfr, congrArg (·.2.2.2) hfr⟩
  have hBrbe : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    intro t' hsame
    let s' := {t' with regs :=
      Register.__ExclusiveMonitorSet.set (Register.__ExclusiveMonitorSet.get s.regs) t'.regs}
    have hs : Drive.Same s s' := same_restore_mon hsame
    obtain ⟨u, hu, _⟩ := hSR.off.brbeOff s' hs
    have hRel := actionRequires_run
      (FlagQuery.branchRecordAllowedQuery s.regs.PSTATE.EL)
      (fun _ hl => hl) s' t' (hAgBr t') rfl
    rw [hu] at hRel
    cases ht' : BranchRecordAllowed s.regs.PSTATE.EL t' with
    | error e st => rw [ht'] at hRel; exact hRel.elim
    | ok v st =>
      rw [ht'] at hRel
      rcases hRel with ⟨rfl, _, _⟩
      have hfr := br_rmte s.regs.PSTATE.EL t' false st ht'
      exact ⟨st, ht', congrArg Prod.fst hfr, congrArg (·.2.1) hfr,
        congrArg (·.2.2.1) hfr, congrArg (·.2.2.2) hfr⟩
  have hSpeIdle : (Register.SPESampleInFlight).get t.regs = false := by
    have h0 := hSR.off.speIdle
    simpa [t, Register.SPESampleInFlight, Register.__ExclusiveMonitorSet, Regs.ref_Bool,
      RegMap.set] using h0
  exact ⟨{
    off := {
      mdscr := hSR.off.mdscr
      noHalt := { edscr := hEdscr, edeccr := hEdeccr, edecr := hSR.off.noHalt.edecr }
      speOff := hSpe
      speIdle := hSpeIdle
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

end IsaWitness.ModelIface.Step.S3MemHelpers
