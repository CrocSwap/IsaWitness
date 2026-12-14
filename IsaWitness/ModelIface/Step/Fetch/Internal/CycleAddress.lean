/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddressBase
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The instruction-fetch address prelude preserves user readiness and translation scope.
The model writes the two step-advance flags before reading the PC. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Exception.Drive (Same Keeps)

set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.Std.UserView.CycleAddress

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.EDSCR_read AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.EDECCR_read AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.TranslationRegime AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.EL2Enabled AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.HaveRME AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.Have52BitPAExt AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_PAMax AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.CurrentSecurityState AdvKeep AdvAuto by adv_keep_tac AdvAuto
#prop_gen ArmFull.Functions.CreateAccDescIFetch AdvKeep AdvAuto by adv_keep_tac AdvAuto

private theorem cfgAt_AdvanceIT (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceIT b s) va = cfgAt s va := by
  unfold cfgAt
  simp only [runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.TranslationRegime _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.EL2Enabled _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.HaveRME _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.Have52BitPAExt _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_PAMax _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    runVal_write (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.ShouldAdvanceIT b s).regs =
      Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W Register.ShouldAdvanceIT b s).regs =
      Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W Register.ShouldAdvanceIT b s).regs =
      Register.TCR_EL2.get s.regs from rfl]

private theorem cfgAt_AdvanceSS (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceSS b s) va = cfgAt s va := by
  unfold cfgAt
  simp only [runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.TranslationRegime _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.EL2Enabled _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.HaveRME _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.Have52BitPAExt _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_PAMax _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    runVal_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.ShouldAdvanceSS b s).regs =
      Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W Register.ShouldAdvanceSS b s).regs =
      Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W Register.ShouldAdvanceSS b s).regs =
      Register.TCR_EL2.get s.regs from rfl]

theorem answers_write {α τ : Type} {R : RegisterRef Regs τ} {p : SailM α} {a : α}
    (frame : WKeep R p) (s : State) (v : τ) (answer : Debug.Answers p s a) :
    Debug.Answers p (W R v s) a := by
  intro t same
  let u : State := {t with regs := s.regs}
  have hs : Same s u := ⟨rfl, same.2.1, same.2.2.1, same.2.2.2⟩
  have ht : W R v u = t := by
    have hr : t.regs = R.set v s.regs := same.1
    cases t
    simp_all [W, u]
  obtain ⟨u', result, regs, mem, tags, events⟩ := answer u hs
  have eqRun := (wKeep_iff R p).1 frame v u
  rw [ht, result] at eqRun
  refine ⟨W R v u', eqRun, ?_, mem, tags, events⟩
  rw [← ht]
  simp only [W, regs]


private theorem fetchScope_AdvanceIT (s : State) (b : Bool) (h : FetchScope s) :
    FetchScope (W Register.ShouldAdvanceIT b s) := by
  obtain ⟨acc, c, hacc, hs⟩ := h.scope
  refine ⟨⟨h.ready.el0, h.ready.aarch64, h.ready.legal, h.ready.aligned, h.ready.noStep⟩,
    h.softwareStepOff, ⟨acc, c, ?_, ?_⟩⟩
  · simpa only [ifetchAcc, runVal_write
      (AdvKeep.it (AdvAuto.ArmFull.Functions.CreateAccDescIFetch _))] using hacc
  · refine {
      cfg := ?_
      el0 := hs.el0
      nonsecure := hs.nonsecure
      kind := hs.kind
      plain := hs.plain
      s1on := ?_
      execEL0 := hs.execEL0
      aarch64 := hs.aarch64
      aa64el0 := hs.aa64el0
      noA32 := hs.noA32
      curSS := ?_
      noSPE := hs.noSPE
      debugQuiet := ?_
      descMem := hs.descMem }
    · simpa only [cfgAt_AdvanceIT,
        show (W Register.ShouldAdvanceIT b s).regs._PC = s.regs._PC from rfl] using hs.cfg
    · simpa only [runVal_write
        (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    · simpa only [runVal_write
        (AdvKeep.it (AdvAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    · simpa only [runVal_write
        (AdvKeep.it (AdvAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        runVal_write
        (AdvKeep.it (AdvAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
        show Register.MDSCR_EL1.get (W Register.ShouldAdvanceIT b s).regs = Register.MDSCR_EL1.get
          s.regs
          from rfl] using hs.debugQuiet

private theorem stepReady_AdvanceIT (s : State) (b : Bool) (h : StepReady s) :
    StepReady (W Register.ShouldAdvanceIT b s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact answers_write (AdvKeep.it (AdvAuto.ArmFull.Functions.EDSCR_read _)) s b edscr
  · exact answers_write (AdvKeep.it (AdvAuto.ArmFull.Functions.EDECCR_read _)) s b
      h.off.noHalt.edeccr
  · exact answers_write (AdvKeep.it (AdvAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s b h.off.speOff
  · exact answers_write (AdvKeep.it (AdvAuto.ArmFull.Functions.BranchRecordAllowed _))
      s b h.off.brbeOff

private theorem fetchScope_AdvanceSS (s : State) (b : Bool) (h : FetchScope s) :
    FetchScope (W Register.ShouldAdvanceSS b s) := by
  obtain ⟨acc, c, hacc, hs⟩ := h.scope
  refine ⟨⟨h.ready.el0, h.ready.aarch64, h.ready.legal, h.ready.aligned, h.ready.noStep⟩,
    h.softwareStepOff, ⟨acc, c, ?_, ?_⟩⟩
  · simpa only [ifetchAcc, runVal_write
      (AdvKeep.ss (AdvAuto.ArmFull.Functions.CreateAccDescIFetch _))] using hacc
  · refine {
      cfg := ?_
      el0 := hs.el0
      nonsecure := hs.nonsecure
      kind := hs.kind
      plain := hs.plain
      s1on := ?_
      execEL0 := hs.execEL0
      aarch64 := hs.aarch64
      aa64el0 := hs.aa64el0
      noA32 := hs.noA32
      curSS := ?_
      noSPE := hs.noSPE
      debugQuiet := ?_
      descMem := hs.descMem }
    · simpa only [cfgAt_AdvanceSS,
        show (W Register.ShouldAdvanceSS b s).regs._PC = s.regs._PC from rfl] using hs.cfg
    · simpa only [runVal_write
        (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    · simpa only [runVal_write
        (AdvKeep.ss (AdvAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    · simpa only [runVal_write
        (AdvKeep.ss (AdvAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        runVal_write
        (AdvKeep.ss (AdvAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
        show Register.MDSCR_EL1.get (W Register.ShouldAdvanceSS b s).regs = Register.MDSCR_EL1.get
          s.regs
          from rfl] using hs.debugQuiet

private theorem stepReady_AdvanceSS (s : State) (b : Bool) (h : StepReady s) :
    StepReady (W Register.ShouldAdvanceSS b s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact answers_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.EDSCR_read _)) s b edscr
  · exact answers_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.EDECCR_read _)) s b
      h.off.noHalt.edeccr
  · exact answers_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s b h.off.speOff
  · exact answers_write (AdvKeep.ss (AdvAuto.ArmFull.Functions.BranchRecordAllowed _))
      s b h.off.brbeOff

/-- The exact Sail address prelude preserves the architectural and translation premises of a user
  fetch. -/
theorem userFetchAddr_ready {s t : State} {pc : BitVec 64}
    (ready : StepReady s) (scope : FetchScope s) (outcome : userFetchAddr s = .ok pc t) :
    StepReady t ∧ FetchScope t := by
  rw [userFetchAddr_run s ready.user.aarch64] at outcome
  rw [← (EStateM.Result.ok.inj outcome).2]
  change StepReady (W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false s)) ∧
    FetchScope (W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false s))
  exact ⟨stepReady_AdvanceSS _ _ (stepReady_AdvanceIT _ _ ready),
    fetchScope_AdvanceSS _ _ (fetchScope_AdvanceIT _ _ scope)⟩


end IsaWitness.Std.UserView.CycleAddress
end
