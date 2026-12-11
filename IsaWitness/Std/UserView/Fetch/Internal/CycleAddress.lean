/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Fetch.Internal.FetchCongr
public import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase

public section

/-! The instruction-fetch address prelude preserves user readiness and translation scope.
The model writes the two step-advance flags before reading the PC. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Exception.Drive (Same Keeps)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.Std.UserView.CycleAddress

write_keep AdvanceITKeep : Register.ShouldAdvanceIT

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled AdvanceITKeep AdvanceITAuto by
  write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed AdvanceITKeep AdvanceITAuto by
  write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.EDSCR_read AdvanceITKeep AdvanceITAuto by
  write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.EDECCR_read AdvanceITKeep AdvanceITAuto by
  write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.TranslationRegime AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.EL2Enabled AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.HaveRME AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.Have52BitPAExt AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_PAMax AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.CurrentSecurityState AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto

#prop_gen ArmFull.Functions.CreateAccDescIFetch AdvanceITKeep AdvanceITAuto by write_keep_tac AdvanceITKeep AdvanceITAuto
private theorem cfgAt_AdvanceIT (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceIT b s) va = cfgAt s va := by
  unfold cfgAt
  simp only [FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.ShouldAdvanceIT b s).regs = Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W Register.ShouldAdvanceIT b s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W Register.ShouldAdvanceIT b s).regs = Register.TCR_EL2.get s.regs from rfl]


write_keep AdvanceSSKeep : Register.ShouldAdvanceSS

#prop_gen ArmFull.Functions.TranslationRegime AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.EL2Enabled AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.HaveRME AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.Have52BitPAExt AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_PAMax AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.CurrentSecurityState AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto

#prop_gen ArmFull.Functions.CreateAccDescIFetch AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
private theorem cfgAt_AdvanceSS (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceSS b s) va = cfgAt s va := by
  unfold cfgAt
  simp only [FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.ShouldAdvanceSS b s).regs = Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W Register.ShouldAdvanceSS b s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W Register.ShouldAdvanceSS b s).regs = Register.TCR_EL2.get s.regs from rfl]


/-- A commuting register write preserves an answer stable under equal observations. -/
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
  · simpa only [ifetchAcc, FetchCongr.runVal_write
      ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.CreateAccDescIFetch _))] using hacc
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
    · simpa only [FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    · simpa only [FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    · simpa only [FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
        show Register.MDSCR_EL1.get (W Register.ShouldAdvanceIT b s).regs = Register.MDSCR_EL1.get s.regs
          from rfl] using hs.debugQuiet

private theorem stepReady_AdvanceIT (s : State) (b : Bool) (h : StepReady s) :
    StepReady (W Register.ShouldAdvanceIT b s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact answers_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.EDSCR_read _)) s b edscr
  · exact answers_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.EDECCR_read _)) s b h.off.noHalt.edeccr
  · exact answers_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s b h.off.speOff
  · exact answers_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.BranchRecordAllowed _))
      s b h.off.brbeOff

#prop_gen ArmFull.Functions.EDSCR_read AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.EDECCR_read AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed AdvanceSSKeep AdvanceSSAuto by write_keep_tac AdvanceSSKeep AdvanceSSAuto
private theorem fetchScope_AdvanceSS (s : State) (b : Bool) (h : FetchScope s) :
    FetchScope (W Register.ShouldAdvanceSS b s) := by
  obtain ⟨acc, c, hacc, hs⟩ := h.scope
  refine ⟨⟨h.ready.el0, h.ready.aarch64, h.ready.legal, h.ready.aligned, h.ready.noStep⟩,
    h.softwareStepOff, ⟨acc, c, ?_, ?_⟩⟩
  · simpa only [ifetchAcc, FetchCongr.runVal_write
      ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.CreateAccDescIFetch _))] using hacc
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
    · simpa only [FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    · simpa only [FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    · simpa only [FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
        show Register.MDSCR_EL1.get (W Register.ShouldAdvanceSS b s).regs = Register.MDSCR_EL1.get s.regs
          from rfl] using hs.debugQuiet

private theorem stepReady_AdvanceSS (s : State) (b : Bool) (h : StepReady s) :
    StepReady (W Register.ShouldAdvanceSS b s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact answers_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.EDSCR_read _)) s b edscr
  · exact answers_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.EDECCR_read _)) s b h.off.noHalt.edeccr
  · exact answers_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s b h.off.speOff
  · exact answers_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.BranchRecordAllowed _))
      s b h.off.brbeOff

/-- The exact Sail address prelude preserves the architectural and translation premises of a user fetch. -/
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
