/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveFetchHyp
public import IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
import all IsaWitness.Std.Cycle.Proof.S3FetchExc
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.WKeep (W)
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

/-- Readiness at the real pre-fetch state `s4`: user-ready, step-ready, cycle-start PC/PSTATE/features/memory,
configuration and fetch view; fetch scope carries over. -/
theorem sve_s4_chain (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : SveFetchHyp s c acc) (hbtt : BttNotReset s.regs) (s4 : State) (drawn : __InstrEnc × BitVec 32)
    (hreach : ReachFetch s s4 drawn) :
    UserReadyCycle s4 ∧ StepReady s4 ∧ s4.regs._PC = s.regs._PC ∧ s4.regs.PSTATE = s.regs.PSTATE ∧
      s4.regs.FeatureImpl = s.regs.FeatureImpl ∧ s4.mem = s.mem ∧
      (∀ va, cfgAt s4 va = cfgAt s va) ∧ (∀ va, fetchWord? s4 va = fetchWord? s va) ∧
      (FetchScope s → FetchScope s4) ∧
      Register.SCR_EL3.get s4.regs = Register.SCR_EL3.get s.regs ∧ Register.ShouldAdvanceIT.get s4.regs = false := by
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hreach
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hready := h.ready
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady hready hbtt
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hs2 : s2 = s1 := by
    rw [resetCheck_notReset s1 hStep1.btt] at hreset
    exact (EStateM.Result.ok.inj hreset).2.symm
  subst hs2
  have hsPrefEq : s3 = W CyclePrefix.pipeRegister () s2 :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
  have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
  have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
  have hs4 : s4 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
  have hsAddrW : s4 = W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false s3) := hs4
  have hStepAddr : StepReady s4 := by
    rw [hsAddrW]
    exact CycleAddress.stepReady_AdvanceSS _ _ (CycleAddress.stepReady_AdvanceIT _ _ hStepPref)
  have hRegs1 : s2.regs = s0.regs := hSame1.1
  have hKernel1 : KernelMaintainedCfg s2.regs := hRegs1.symm ▸ hready.cfg.software
  have hKernelPref : KernelMaintainedCfg s3.regs := by
    rw [hsPrefEq]; exact kernelCfg_pipe s2.regs hKernel1
  have hKernelAddr : KernelMaintainedCfg s4.regs := by
    rw [hs4]
    refine ⟨fun a ha => ?_, hKernelPref.edscrNonDebug, hKernelPref.mair, hKernelPref.e0pd1⟩
    have hold := hKernelPref.atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hold
  have hCensus1 : CensusReady s2.regs := hRegs1.symm ▸ hready.census
  have hCensusPref : CensusReady s3.regs := by
    rw [hsPrefEq]
    exact censusReady_of_fields (r1 := s2.regs) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCensus1
  have hImpl1 : ImplementationParametersWellFormed s2.regs := hRegs1.symm ▸ hready.implementationParameters
  have hImplPref : ImplementationParametersWellFormed s3.regs := by
    rw [hsPrefEq]; exact implParams_of_fields rfl rfl hImpl1
  have hSee1 : Register.SEE.get s2.regs < 0 := hRegs1.symm ▸ hready.seeClean
  have hNoTx1 : featureAt s2.regs .FEAT_TME = false ∨ s2.regs.TSTATE.depth = 0 := hRegs1.symm ▸ hready.noTx
  have hCatch1 : Exception.CatchQuiet s2 := by unfold Exception.CatchQuiet; rw [hRegs1]; exact hready.cfg.catchQuiet
  have hUserReadyAddr : UserReadyCycle s4 := by
    rw [hs4]
    exact {
    el0 := (hs4 ▸ hStepAddr).user.el0
    aarch64 := (hs4 ▸ hStepAddr).user.aarch64
    aa64el0 := (hs4 ▸ hStepAddr).user.aa64el0
    noAArch32Above := (hs4 ▸ hStepAddr).user.noAArch32Above
    implementationParameters := implParams_of_fields rfl rfl hImplPref
    securityEncoding := (hs4 ▸ hStepAddr).user.securityEncoding
    census := censusReady_of_fields (r1 := s3.regs) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hCensusPref
    seeClean := by
      change Register.SEE.get s3.regs < 0
      rw [hsPrefEq]; exact hSee1
    noTx := by
      change featureAt s3.regs .FEAT_TME = false ∨ s3.regs.TSTATE.depth = 0
      rw [hsPrefEq]; exact hNoTx1
    cfg := {
      software := hs4 ▸ hKernelAddr
      debugOff := (hs4 ▸ hStepAddr).off
      catchQuiet := by
        unfold Exception.CatchQuiet
        change (s3.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
        rw [hsPrefEq]; exact hCatch1
      cycleReady := (hs4 ▸ hStepAddr).cycle
    }
  }
  refine ⟨hUserReadyAddr, hStepAddr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hs4]; rfl⟩
  · rw [hs4]; change s3.regs._PC = s0.regs._PC; rw [hsPrefEq]
    exact show s2.regs._PC = s0.regs._PC from congrArg Regs._PC hRegs1
  · rw [hs4]; change s3.regs.PSTATE = s0.regs.PSTATE; rw [hsPrefEq]
    exact show s2.regs.PSTATE = s0.regs.PSTATE from congrArg Regs.PSTATE hRegs1
  · rw [hs4]; change s3.regs.FeatureImpl = s0.regs.FeatureImpl; rw [hsPrefEq]
    exact show s2.regs.FeatureImpl = s0.regs.FeatureImpl from congrArg Regs.FeatureImpl hRegs1
  · rw [hs4]; change s3.mem = s0.mem; rw [hsPrefEq]; exact hSame1.2.1
  · intro va
    rw [hsAddrW, cfgAt_AdvanceSS, cfgAt_AdvanceIT, hsPrefEq, CyclePrefix.cfgAt_Pipe]
    exact Translate.Proof.cfgAt_regs_only s0 s2 va hRegs1
  · intro va
    rw [hsAddrW, fetchWord_AdvanceSS, fetchWord_AdvanceIT, hsPrefEq, fetchWord_Pipe]
    exact fetchWord_same hSame1 va
  · intro hscope
    obtain ⟨-, hScope1⟩ := takePending_false_ready hStep0 hscope hpend
    obtain ⟨-, hScopePref⟩ := CyclePrefix.userPrefix_ready hStep1 hScope1 hpref
    exact (CycleAddress.userFetchAddr_ready hStepPref hScopePref haddr).2
  · rw [hs4]; change Register.SCR_EL3.get s3.regs = Register.SCR_EL3.get s0.regs; rw [hsPrefEq]
    exact (show Register.SCR_EL3.get (W CyclePrefix.pipeRegister () s2).regs = Register.SCR_EL3.get s2.regs
      from rfl).trans (congrArg Register.SCR_EL3.get hRegs1)

private theorem sve_fetch_cases (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : SveFetchHyp s c acc) (hbtt : BttNotReset s.regs)
    (hres : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).residuals = [])
    (hIL : s.regs.PSTATE.IL = 0#1) (hsync : CycleSynchronousEntryConfig s.regs)
    (hsec : UserView.NonSecureCycle s.regs)
    (s4 : State) (drawn : __InstrEnc × BitVec 32) (hreach : ReachFetch s s4 drawn) :
    ((∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∃ pa a g p sF sF0, alt.outcome = .ok pa a g p ∧
          (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, altWord s c alt pa) sF ∧
          (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, altWord s c alt pa) sF0 ∧
          sF.regs = fetchRegs s4 s4.regs._PC ∧ StepReady sF) ∨
      (∃ tE t cls,
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .error (.User (.Error_ExceptionTaken ())) tE ∧
        ExceptionOutcomeFrom fetchEntryFp cls s4 tE ∧ SyncEnd tE t ∧ EdscrOk t ∧
        (cls = .instrAbort ∨ cls = .alignment))) ∧
      ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
          alt.outcome = .fault k lvl) →
        ∀ r sF, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 ≠ .ok r sF) := by
  obtain ⟨hU4, hStep4, hPC, -, hFI, hMem, hCfg, hFW, hScopeT, hSCR4, hIT4⟩ :=
    sve_s4_chain s c acc h hbtt s4 drawn hreach
  have hsec4 : UserView.NonSecureCycle s4.regs := by
    have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI]
    unfold UserView.NonSecureCycle at hsec ⊢
    exact ⟨by rw [hfeat]; exact hsec.1, by simpa only [Regime.haveEL, hfeat] using hsec.2.1,
      by rw [hSCR4]; exact hsec.2.2⟩
  have hsync4 : CycleSynchronousEntryConfig s4.regs := by
    have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI]
    have hl := hsync.1
    exact ⟨⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      hU4.implementationParameters⟩,
      by rw [hfeat]; exact hsync.2.1,
      by rw [hfeat]; exact hsync.2.2⟩
  by_cases hal : s.regs._PC.toNat % 4 = 0
  · have hIn : Translate.InScope s s.regs._PC acc c := by cases h.tr <;> assumption
    have scope0 : FetchScope s :=
      ⟨⟨h.ready.el0, h.ready.aarch64, hIL, hal, h.noStep⟩, h.ready.cfg.debugOff.mdscr.1, ⟨acc, c, h.hacc, hIn⟩⟩
    have scope4 := hScopeT scope0
    obtain ⟨a', st, -, ha', -, hfa, -, -⟩ := ifetchAcc_run h.hacc
    subst ha'
    have hmemOf : memOf s4 = memOf s := by unfold memOf; rw [hMem]
    cases h.tr with
    | mapped inScope mp allOk =>
      have hlen := Translate.singleAlt c (memOf s) (accessOf a' true) s.regs._PC hres
      obtain ⟨alt, halt⟩ : ∃ alt, (translate c (memOf s) (accessOf a' true) s.regs._PC).alts = [alt] := by
        cases hx : (translate c (memOf s) (accessOf a' true) s.regs._PC).alts with
        | nil => rw [hx] at hlen; cases hlen
        | cons x l =>
          cases l with
          | nil => exact ⟨x, rfl⟩
          | cons y l => rw [hx] at hlen; simp at hlen
      have hmem' : alt ∈ (translate c (memOf s) (accessOf a' true) s.regs._PC).alts := by rw [halt]; simp
      obtain ⟨pa, a, g, p, hok, hmmio, -, hbacked⟩ := allOk alt hmem'
      have hokRes : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, alt.update) := by
        rw [← hfa]; unfold okResult; rw [halt]
        rcases alt with ⟨o, u⟩
        simp only at hok
        subst hok
        rfl
      have hw : fetchWord? s s.regs._PC = some (altWord s c alt pa) :=
        fetchWord_readWordLE s _ c pa alt.update hIn.cfg hal hokRes hmmio hbacked
      obtain ⟨sF0, -, -, -, hrun0, -⟩ := s4_fetchInstr_mapped s scope0 _ hw
      have hw4 : fetchWord? s4 s4.regs._PC = some (altWord s c alt pa) := by rw [hFW, hPC]; exact hw
      obtain ⟨sF, -, -, -, hrun4, -, -, hregs4, -, -⟩ := s4_fetchInstr_mapped s4 scope4 _ hw4
      obtain ⟨t', hF', hSt', -⟩ := CycleExecuteFrames.fetch_success_ready_config s4 hStep4 scope4 _ hw4
      have hteq : t' = sF := (EStateM.Result.ok.inj (hF'.symm.trans hrun4)).2
      subst hteq
      rw [hPC] at hrun4
      refine ⟨Or.inl ⟨alt, hmem', pa, a, g, p, t', sF0, hok, hrun4, hrun0, hregs4, hSt'⟩, ?_⟩
      rintro ⟨k, lvl, hall⟩
      have hf := hall alt hmem'
      rw [hok] at hf
      cases hf
    | fault k lvl inScope mp allFault =>
      have hcfg4 : cfgAt s4 s4.regs._PC = some c := by rw [hCfg, hPC]; exact inScope.cfg
      have hall4 : ∀ alt ∈ (translate c (memOf s4) fetchAccess s4.regs._PC).alts,
          ∃ kind level, alt.outcome = .fault kind level := by
        rw [hmemOf, hPC, ← hfa]; exact fun alt hm => ⟨k, lvl, allFault alt hm⟩
      have hnoUpd4 : ∀ alt ∈ (translate c (memOf s4) fetchAccess s4.regs._PC).alts,
          ∀ k l, alt.outcome = .fault k l → alt.update = none := by
        rw [hmemOf, hPC, ← hfa]
        intro alt hm k' l' ho
        exact Translate.faultNoUpdate c _ _ _ alt k' l' hm ho (Or.inl hres)
      obtain ⟨tE, hF, hOut, t, hEnd, hEd⟩ := fetchFault_entry s4 hU4 scope4 c hcfg4 hall4 hnoUpd4 hsync4 hsec4 hIT4
      rw [hPC] at hF
      exact ⟨Or.inr ⟨tE, t, .instrAbort, hF, hOut, hEnd, hEd, Or.inl rfl⟩,
        fun _ r sF hok => by rw [hok] at hF; cases hF⟩
  · obtain ⟨tE, hF, hOut, t, hEnd, hEd⟩ := fetchAlign_entry s4 hU4 (by rw [hPC]; exact hal) hsync4 hsec4 hIT4
    rw [hPC] at hF
    exact ⟨Or.inr ⟨tE, t, .alignment, hF, hOut, hEnd, hEd, Or.inr rfl⟩,
      fun _ r sF hok => by rw [hok] at hF; cases hF⟩


theorem sve_fetchInstr_ok_facts (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : SveFetchHyp s c acc) (hbtt : BttNotReset s.regs)
    (hres : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).residuals = [])
    (hIL : s.regs.PSTATE.IL = 0#1) (hsync : CycleSynchronousEntryConfig s.regs)
    (hsec : UserView.NonSecureCycle s.regs)
    (s4 : State) (drawn : __InstrEnc × BitVec 32) (hreach : ReachFetch s s4 drawn)
    (r : __InstrEnc × BitVec 32) (sF : State)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok r sF) :
    ∃ w, r = (.__A64, w) ∧ sF.regs = fetchRegs s4 s4.regs._PC ∧ StepReady sF ∧
      ∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          w = readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa := by
  obtain ⟨hc, -⟩ := sve_fetch_cases s c acc h hbtt hres hIL hsync hsec s4 drawn hreach
  rcases hc with ⟨alt, hm, pa, a, g, p, sF', -, hok, hrun4, -, hregs, hstep⟩ | ⟨tE, -, cls, hE, -⟩
  · obtain ⟨hr, hs⟩ := EStateM.Result.ok.inj (hF.symm.trans hrun4)
    subst hr hs
    exact ⟨_, rfl, hregs, hstep, alt, hm, pa, a, g, p, hok, rfl⟩
  · rw [hF] at hE; cases hE

end
end IsaWitness.Chip.GB10
