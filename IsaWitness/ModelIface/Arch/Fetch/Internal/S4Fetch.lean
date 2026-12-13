/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.Cycle.Interface.S6
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.EntryAbortRoute
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortTarget
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
import IsaWitness.ModelIface.Arch.Exception.Internal.Walk

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [AbortHandoff.Facts.Part0]
  [AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
  [EntryLiveness.Facts]
  [EntryReportRuns.Facts]
  [AbortTarget.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
open AbortHandoff.Facts.Part0
open AbortHandoff.Facts.Part1
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts
open EntryLiveness.Facts
open EntryReportRuns.Facts
open AbortTarget.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open EntryIesbObserved.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
/- NEW (SPRINT-90, CHEAP-60, D796): verbatim port of v10 `Cycle/Proof/S4Fetch`; lemmas rewrite lacks
are
fields of the landed Facts classes above or of the new `Arch.Fetch.Internal.S4Frames`. -/

public section

/-- **S4 (mapped fetch).**
When the stage-1 translation maps PC to a readable word `w`, `__FetchInstr s.regs._PC` returns
`(.__A64, w)` at `t` with exact descriptor update `t.mem = applyUpdate c.ee s.mem u` and
`InGuardedPage` set to the page's guarded bit. -/
theorem s4_fetchInstr_mapped (s : State) (scope : FetchScopeNS s) (w : BitVec 32)
    (hword : fetchWord? s s.regs._PC = some w) :
    ∃ (t : State) (c : Translate.Cfg) (pa : Nat) (u : Option LeafUpdate),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t ∧
      cfgAt s s.regs._PC = some c ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      t.regs = fetchRegs s s.regs._PC ∧
      t.mem = applyUpdate c.ee s.mem u ∧
      el0FetchGuarded? s s.regs._PC = some (Register.InGuardedPage.get t.regs) := by
  obtain ⟨t, c, pa, u, hrun, hcfg, hok, hregs, hmem⟩ :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.fetchProducer s scope w hword
  obtain ⟨t2, hrun2, hgp⟩ :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.fetch_word_and_guarded
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts.translateEquiv scope
      hword
  have hteq : t2 = t := (EStateM.Result.ok.inj (hrun2.symm.trans hrun)).2
  subst t2
  exact ⟨t, c, pa, u, hrun, hcfg, hok, hregs, hmem, hgp⟩

/-- **S4 (faulting fetch — restated unconditional, zero guarded implications on existential
states).**
Hypotheses are ONLY about input state `s`. When every stage-1 translation alternative faults,
`__FetchInstr s.regs._PC` unconditionally raises `Error_ExceptionTaken ()` at `t` with an
instruction-abort exception-entry receipt from `evState` pinned to `s` (`evState.regs._PC =
s.regs._PC`,
`evState.regs.PSTATE.EL = 0#2`, so `ELR_el = s.regs._PC` at `el ∈ {EL1, EL2}`). -/
theorem s4_fetchInstr_fault
    (s : State) (hready : UserReadyCycle s) (scope : FetchScopeNS s)
    (c : Translate.Cfg)
    (hcfg : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (hsync : CycleSynchronousEntryConfig s.regs) :
    ∃ (t evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      evState.regs._PC = s.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .instrAbort ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec s.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .instrAbort evState t := by
  have hUser : Debug.UserCtx s := {
    el0 := hready.el0
    aarch64 := hready.aarch64
    aa64el0 := hready.aa64el0
    noAArch32Above := hready.noAArch32Above
    securityEncoding := hready.securityEncoding
    pmuCounters := hready.census.pmuCounters
  }
  obtain ⟨ad, beforeAbort, tail, shape, access, ctxAbort, gp, hAbortRegs, hFetchEq⟩ :=
    IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.actualFetchAbortCut s scope c hcfg
        allFaults hUser hsync.2.2
  have hAbortPC : beforeAbort.regs._PC = s.regs._PC := by
    rw [hAbortRegs]; cases gp <;> rfl
  have hHaltedS : haltedAt s.regs = false :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.haltedAt_of_off hready.cfg.debugOff
  have hHaltedAbort : haltedAt beforeAbort.regs = false := by
    rw [hAbortRegs]; cases gp <;> exact hHaltedS
  have hQuietAbort : Exception.CatchQuiet beforeAbort := by
    unfold Exception.CatchQuiet; rw [hAbortRegs]; cases gp <;> exact hready.cfg.catchQuiet
  have hLivenessAbort : Exception.EntryLivenessConfig beforeAbort.regs := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by
        rw [hAbortRegs]; cases gp <;> rfl
    have hint : beforeAbort.regs.bank_Int = s.regs.bank_Int := by rw [hAbortRegs]; cases gp <;> rfl
    have hfeat : ∀ f, featureAt beforeAbort.regs f = featureAt s.regs f := fun f =>
        by simp [featureAt, hfi]
    have hl := hsync.1
    exact ⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by
          rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      by
        have hsve : beforeAbort.regs.bank_Int .__max_implemented_sveveclen = s.regs.bank_Int
            .__max_implemented_sveveclen :=
          congrFun hint .__max_implemented_sveveclen
        have hsme : beforeAbort.regs.bank_Int .__max_implemented_smeveclen = s.regs.bank_Int
            .__max_implemented_smeveclen :=
          congrFun hint .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hl.2.2.2.2.2.2.2.2⟩
  have hNoRmeAbort : featureAt beforeAbort.regs .FEAT_RME = false := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by
        rw [hAbortRegs]; cases gp <;> rfl
    simp [featureAt, hfi]; exact hsync.1.2.2.2.2.1
  have hNoTmeAbort : featureAt beforeAbort.regs .FEAT_TME = false := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by
        rw [hAbortRegs]; cases gp <;> rfl
    simp [featureAt, hfi]; exact hsync.2.1
  have hNoPfarAbort : featureAt beforeAbort.regs .FEAT_PFAR = false := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by
        rw [hAbortRegs]; cases gp <;> rfl
    simp [featureAt, hfi]; exact hsync.1.2.2.2.2.2.1
  obtain ⟨u, hDebug, uRegs, _, _, _⟩ := rq_isDebugException beforeAbort ad.fault shape beforeAbort
      (same_refl' beforeAbort)
  have hKind : (ad.fault.access.acctype == .AccessType_IFETCH) = true := by rw [access]; rfl
  have hGpc : (ad.fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [shape.noGpc]; rfl
  have hRoute : AArch64_Abort s.regs._PC ad.fault beforeAbort =
      instructionAbortRoute AArch64_TakeException s.regs._PC ad.fault u := by
    rw [← IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.fetchAbortRoute_agrees]
    simp only [fetchAbortRoute, bind, EStateM.bind, hDebug, Bool.false_eq_true, ite_false, ite_true,
      hGpc, Pure.pure, EStateM.pure, hKind]
  have userU := userCtx_congr ctxAbort uRegs
  have noAsync : ad.fault.statuscode ≠ .Fault_AsyncExternal := by
    rcases shape.code with h | h | h | h | h <;> rw [h] <;> intro he <;> cases he
  obtain ⟨Y, tPre, ⟨rec, b, bs, kept, rfl⟩, ts, ht⟩ :=
    instructionAbortRoute_lead AArch64_TakeException s.regs._PC ad.fault u _ false _ _ shape.noGpc
      (Or.inl userU.el0) noAsync (rq_isExternalAbort u ad.fault shape) (rq_dfault u) (rq_rme u)
      (rq_el2Enabled u userU.noAArch32Above.2.2) (rq_isSecondStage u ad.fault shape)
      (fun t same => keeps_absyn _ _ _ _ t (userCtx_congr userU same.1) shape)
  obtain ⟨s', hSyn, _, _, _, _⟩ := kept
  have bRegs : b.regs = beforeAbort.regs := bs.1.trans uRegs
  have bPfar : featureAt b.regs .FEAT_PFAR = false := by rwa [bRegs]
  obtain ⟨rKind, rPa⟩ := instructionAbortSyndrome_fields _ _ _ b s' rec shape bPfar hSyn
  obtain ⟨entry, hLog, logRegs⟩ : ∃ out, take_exception (some ad.fault) tPre = .ok () out ∧
      out.regs = tPre.regs := ⟨_, rfl, rfl⟩
  let target := abortTarget (Regime.el2Enabled u).1 ((Register.HCR_EL2.get u.regs).getLsbD 27) false
  have targetLevels : target = EL1 ∨ target = EL2 := by
    unfold target abortTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have targetEnabled (atEl2 : target = EL2) : (Regime.el2Enabled u).1 = true :=
    abortTarget_el2 _ _ _ atEl2
  have entryRegs := logRegs.trans ts.1
  have entryFrame : entry.regs = beforeAbort.regs := entryRegs.trans uRegs
  have ctx := IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.exceptionEntry_ctx_of_halted
      entry entry (same_refl' entry)
    (userCtx_congr userU entryRegs) (by rwa [entryFrame])
    (by rwa [entryFrame]) (by rwa [entryFrame]) target targetLevels
    (fun is2 => (AbortHandoff.Facts.Part1.el2Enabled_congr u entry entryRegs
                  userU.noAArch32Above.2.2).trans (targetEnabled is2))
  have entryQuiet : Exception.CatchQuiet entry := by
    unfold Exception.CatchQuiet at *; rwa [entryFrame]
  have configuration : Exception.EntryLivenessConfig entry.regs := by rwa [entryFrame]
  have kind : Exception.EntryLivenessKind rec.exceptype := by
    rw [rKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have length : Exception.EntryReportReadsLength rec.exceptype → entry.regs.__ThisInstrEnc ≠ .__T16
      := by
    rw [rKind, entryReportReadsLength_iff]
    simp
  have hUPC : u.regs._PC = s.regs._PC := (congrArg Regs._PC uRegs).trans hAbortPC
  obtain ⟨final, finished⟩ := takeException_el0_taken target rec u.regs._PC 0 entry ctx entryQuiet
    (by rw [entryRegs]; exact userU.el0) configuration (EntryLivenessRecord_intro kind length rPa)
  have hObs := (EntryIesbObserved.Facts.takeException_observed target rec u.regs._PC 0 entry ctx
      entryQuiet).2
    (.Error_ExceptionTaken ()) final finished
  have hReceipt : Iesb.Receipt Iesb.entrySub target rec s.regs._PC 0 entry final := by
    have hR := hObs.2; rwa [hUPC] at hR
  have hCls : ExceptionClass.ofException rec.exceptype = .instrAbort := by rw [rKind]; rfl
  have hElFinal : final.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hReceipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hFetchFinal : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [hFetchEq]
    simp only [bind, EStateM.bind, hRoute, ht, hLog]
    dsimp only [target] at finished
    rw [finished]
  have hEntryPC : entry.regs._PC = s.regs._PC := (congrArg Regs._PC entryFrame).trans hAbortPC
  have hEntryEL0 : entry.regs.PSTATE.EL = 0#2 := by rw [entryRegs]; exact userU.el0
  have hOut : ExceptionReceiptOutcome .instrAbort entry final :=
    ⟨target, rec, s.regs._PC, 0, targetLevels, hCls.symm, hElFinal, hReceipt⟩
  exact ⟨final, entry, target, rec, hFetchFinal, hEntryPC, hEntryEL0, targetLevels, hCls, hElFinal,
      hReceipt, hOut⟩

theorem syndrome_pavalid (s : State) : (SimdAccess.syndrome s).1.pavalid = false := by
  unfold SimdAccess.syndrome
  dsimp only
  split <;> rfl

/-- The PC-alignment fault taken from EL0: one `AArch64_TakeException` to EL1 or EL2 from a state
whose registers are those at the check. -/
theorem pcAlignmentFault_route (u : State) (el0 : u.regs.PSTATE.EL = 0#2)
    (h3 : featureAt u.regs .FEAT_AA32EL3 = false) :
    ∃ (target : BitVec 2) (entry : State),
      (target = EL1 ∨ target = EL2) ∧ (target = EL2 → (Regime.el2Enabled entry).1 = true) ∧
      entry.regs = u.regs ∧
      AArch64_PCAlignmentFault () u =
        AArch64_TakeException target
          ({ (SimdAccess.syndrome u).1 with
              exceptype := .Exception_PCAlignment, syndrome := 0#25, vaddress := u.regs._PC })
          u.regs._PC ((BitVec.toNat 0x0#4 : Nat) : Int) entry := by
  let s1 := (SimdAccess.syndrome u).2
  have r1 : s1.regs = u.regs := SimdAccess.syndrome_regs u
  let s2 := (Regime.el2Enabled s1).2
  have r2 : s2.regs = u.regs := (Regime.el2Enabled_regs s1).trans r1
  have e2 : (Regime.el2Enabled s2).1 = (Regime.el2Enabled s1).1 :=
    AbortHandoff.Facts.Part1.el2Enabled_congr s1 s2 (Regime.el2Enabled_regs s1) (by
        rw [r1]; exact h3)
  have pcS1 : s1.regs._PC = u.regs._PC := by rw [r1]
  have elS1 : s1.regs.PSTATE.EL = 0#2 := by rw [r1]; exact el0
  unfold AArch64_PCAlignmentFault
  simp only [bind, EStateM.bind, thisInstrAddr_run, SimdAccess.exceptionSyndrome_run]
  rw [show (readReg Register.PSTATE : SailM ProcState) s1 = .ok s1.regs.PSTATE s1 from rfl]
  have cond : ((0#2 : BitVec 2).toNat >b EL1.toNat) = false := by decide
  have pcEq : (SimdAccess.syndrome u).snd.regs._PC = u.regs._PC := pcS1
  simp only [elS1, cond, Bool.false_eq_true, ite_false, pcEq]
  simp only [EStateM.bind, Regime.el2Enabled_run]
  cases hb : (Regime.el2Enabled (SimdAccess.syndrome u).2).1
  · refine ⟨EL1, s2, Or.inl rfl, (fun h => absurd h (by decide)), r2, ?_⟩
    first | rfl | (simp [pure, EStateM.pure]; done) | (simp [pure, EStateM.pure]; rfl)
  · simp only [ite_true]
    have rd : (readReg Register.HCR_EL2 : SailM (BitVec 64)) (Regime.el2Enabled s1).snd =
        .ok (Register.HCR_EL2.get s2.regs) s2 := rfl
    simp only [EStateM.bind, rd, pure, EStateM.pure]
    by_cases tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s2.regs) = 1#1
    · refine ⟨EL2, s2, Or.inr rfl, (fun _ => e2.trans hb), r2, ?_⟩
      have tge' : _get_HCR_EL2_Type_TGE (s2.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) = 1#1 := tge
      simp [tge']
    · refine ⟨EL1, s2, Or.inl rfl, (fun h => absurd h (by decide)), r2, ?_⟩
      have tge' : ¬_get_HCR_EL2_Type_TGE (s2.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) = 1#1 :=
          tge
      simp [tge']

/-- **S4, misaligned PC.** From a user-ready cycle state with a PC that is not a multiple of four,
the fetch takes a PC-alignment exception to EL1 or EL2, with the S6 receipt at the faulting PC. -/
theorem s4_fetchInstr_pcAlignment (s : State) (hready : UserReadyCycle s)
    (hUnaligned : s.regs._PC.toNat % 4 ≠ 0)
    (hsync : UserView.CycleSynchronousEntryConfig s.regs) :
    ∃ (t evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      evState.regs._PC = s.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .alignment ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec s.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .alignment evState t := by
  have hUser : Debug.UserCtx s := {
    el0 := hready.el0
    aarch64 := hready.aarch64
    aa64el0 := hready.aa64el0
    noAArch32Above := hready.noAArch32Above
    securityEncoding := hready.securityEncoding
    pmuCounters := hready.census.pmuCounters
  }
  obtain ⟨u, k, frame, hEq⟩ :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.fetchInstr_pcAlignment_cut s
      hready.el0
    hready.noAArch32Above hready.aa64el0 hready.aarch64 hready.securityEncoding
    hready.cfg.debugOff.mdscr.1 hUnaligned
  have uRegs : u.regs = UserView.cutRegs s := by first | exact frame.1 | exact frame.1.symm
  have userU : Debug.UserCtx u :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.userCtx_cutRegs hUser uRegs
  obtain ⟨target, entry, levels, enabled, entryRegs, route⟩ :=
    pcAlignmentFault_route u userU.el0 userU.noAArch32Above.2.2
  let exc : ExceptionRecord :=
    { (SimdAccess.syndrome u).1 with exceptype := .Exception_PCAlignment, syndrome := 0#25, vaddress
        := u.regs._PC }
  have entryCut : entry.regs = UserView.cutRegs s := entryRegs.trans uRegs
  have userE : Debug.UserCtx entry := userCtx_congr userU entryRegs
  have hHaltedS : haltedAt s.regs = false :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.haltedAt_of_off hready.cfg.debugOff
  have hfi : entry.regs.FeatureImpl = s.regs.FeatureImpl := by rw [entryCut]; rfl
  have hint : entry.regs.bank_Int = s.regs.bank_Int := by rw [entryCut]; rfl
  have hfeat : ∀ f, featureAt entry.regs f = featureAt s.regs f := fun f => by simp [featureAt, hfi]
  have ctx := IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.exceptionEntry_ctx_of_halted
      entry entry (same_refl' entry) userE
    (by rw [entryCut]; exact hHaltedS) (by rw [hfeat]; exact hsync.1.2.2.2.2.1)
    (by rw [hfeat]; exact hsync.2.1) target levels enabled
  have quiet : Exception.CatchQuiet entry := by
    unfold Exception.CatchQuiet; rw [entryCut]; exact hready.cfg.catchQuiet
  have configuration : Exception.EntryLivenessConfig entry.regs := by
    have hl := hsync.1
    exact ⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by
          rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      by
        have hsve : entry.regs.bank_Int .__max_implemented_sveveclen = s.regs.bank_Int
            .__max_implemented_sveveclen :=
          congrFun hint .__max_implemented_sveveclen
        have hsme : entry.regs.bank_Int .__max_implemented_smeveclen = s.regs.bank_Int
            .__max_implemented_smeveclen :=
          congrFun hint .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hl.2.2.2.2.2.2.2.2⟩
  have hOff : ((BitVec.toNat 0x0#4 : Nat) : Int) = 0 := rfl
  rw [hOff] at route
  obtain ⟨final, finished⟩ :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.takeException_el0_taken_fetchKind
      target exc u.regs._PC 0 entry
    ctx quiet userE.el0 configuration (Or.inl rfl) (syndrome_pavalid u)
  have hObs := (EntryIesbObserved.Facts.takeException_observed target exc u.regs._PC 0 entry ctx
      quiet).2
    (.Error_ExceptionTaken ()) final finished
  have hUPC : u.regs._PC = s.regs._PC := by rw [uRegs]; rfl
  have hReceipt : Iesb.Receipt Iesb.entrySub target exc s.regs._PC 0 entry final := by
    have hR := hObs.2; rwa [hUPC] at hR
  have hCls : ExceptionClass.ofException exc.exceptype = .alignment := rfl
  have hElFinal : final.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hReceipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hFetchFinal : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [hEq]
    simp only [bind, EStateM.bind, route]
    rw [finished]
  have hEntryPC : entry.regs._PC = s.regs._PC := by rw [entryCut]; rfl
  have hEntryEL0 : entry.regs.PSTATE.EL = 0#2 := userE.el0
  have hOut : ExceptionReceiptOutcome .alignment entry final :=
    ⟨target, exc, s.regs._PC, 0, levels, hCls.symm, hElFinal, hReceipt⟩
  exact ⟨final, entry, target, exc, hFetchFinal, hEntryPC, hEntryEL0, levels, hCls, hElFinal,
      hReceipt, hOut⟩

/-- **S4, illegal execution state.** From a user-ready cycle state with `PSTATE.IL = 1`, an aligned
in-scope fetch whose word view answers reads the word and then takes the Illegal State exception
to EL1 or EL2, with the S6 receipt at the fetched PC. -/
theorem s4_fetchInstr_illegalState (s : State) (hready : UserReadyCycle s)
    (hAligned : s.regs._PC.toNat % 4 = 0) (hIllegal : s.regs.PSTATE.IL = 1#1)
    (hscope : ∃ (acc : AccessDescriptor) (c : Translate.Cfg),
      UserView.ifetchAcc s = some acc ∧ Translate.InScope s s.regs._PC acc c)
    (word : BitVec 32) (hword : UserView.fetchWord? s s.regs._PC = some word)
    (hsync : UserView.CycleSynchronousEntryConfig s.regs) :
    ∃ (t evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      evState.regs._PC = s.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .otherSync ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec s.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .otherSync evState t := by
  obtain ⟨acc, c, descriptor, scope⟩ := hscope
  obtain ⟨u, k, uRegs, hEq⟩ :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.fetchInstr_illegal_cut s hready.el0
      hready.aarch64
    hready.cfg.debugOff.mdscr.1 hAligned acc c descriptor scope word hword
  have uEL : u.regs.PSTATE.EL = 0#2 := by rw [uRegs]; exact hready.el0
  have uIL : u.regs.PSTATE.IL = 1#1 := by rw [uRegs]; exact hIllegal
  have uFi : u.regs.FeatureImpl = s.regs.FeatureImpl := by rw [uRegs]; rfl
  have uFeat : ∀ f, featureAt u.regs f = featureAt s.regs f := fun f => by simp [featureAt, uFi]
  obtain ⟨target, entry, exc, levels, enabled, entryRegs, excKind, excPa, route⟩ :=
    IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.checkIllegalState_route u uEL uIL (by
        rw [uFeat]; exact hready.noAArch32Above.2.2)
  have entryF : entry.regs = UserView.fetchRegs s s.regs._PC := entryRegs.trans uRegs
  have userE : Debug.UserCtx entry := {
    el0 := by rw [entryF]; exact hready.el0
    aarch64 := by rw [entryF]; exact hready.aarch64
    aa64el0 := by rw [entryF]; exact hready.aa64el0
    noAArch32Above := by rw [entryF]; exact hready.noAArch32Above
    securityEncoding := by rw [entryF]; exact hready.securityEncoding
    pmuCounters := by rw [entryF]; exact hready.census.pmuCounters
  }
  have hHaltedS : haltedAt s.regs = false :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.haltedAt_of_off hready.cfg.debugOff
  have hfi : entry.regs.FeatureImpl = s.regs.FeatureImpl := by rw [entryF]; rfl
  have hint : entry.regs.bank_Int = s.regs.bank_Int := by rw [entryF]; rfl
  have hfeat : ∀ f, featureAt entry.regs f = featureAt s.regs f := fun f => by simp [featureAt, hfi]
  have ctx := IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.exceptionEntry_ctx_of_halted
      entry entry (same_refl' entry) userE
    (by rw [entryF]; exact hHaltedS) (by rw [hfeat]; exact hsync.1.2.2.2.2.1)
    (by rw [hfeat]; exact hsync.2.1) target levels enabled
  have quiet : Exception.CatchQuiet entry := by
    unfold Exception.CatchQuiet; rw [entryF]; exact hready.cfg.catchQuiet
  have configuration : Exception.EntryLivenessConfig entry.regs := by
    have hl := hsync.1
    exact ⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by
          rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      by
        have hsve : entry.regs.bank_Int .__max_implemented_sveveclen = s.regs.bank_Int
            .__max_implemented_sveveclen :=
          congrFun hint .__max_implemented_sveveclen
        have hsme : entry.regs.bank_Int .__max_implemented_smeveclen = s.regs.bank_Int
            .__max_implemented_smeveclen :=
          congrFun hint .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hl.2.2.2.2.2.2.2.2⟩
  obtain ⟨final, finished⟩ :=
      IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts.takeException_el0_taken_fetchKind
      target exc u.regs._PC 0 entry
    ctx quiet userE.el0 configuration (Or.inr excKind) excPa
  have hObs := (EntryIesbObserved.Facts.takeException_observed target exc u.regs._PC 0 entry ctx
      quiet).2
    (.Error_ExceptionTaken ()) final finished
  have hUPC : u.regs._PC = s.regs._PC := by rw [uRegs]; rfl
  have hReceipt : Iesb.Receipt Iesb.entrySub target exc s.regs._PC 0 entry final := by
    have hR := hObs.2; rwa [hUPC] at hR
  have hCls : ExceptionClass.ofException exc.exceptype = .otherSync := by rw [excKind]; rfl
  have hElFinal : final.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hReceipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hFetchFinal : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [hEq]
    simp only [bind, EStateM.bind, route]
    rw [finished]
  have hEntryPC : entry.regs._PC = s.regs._PC := by rw [entryF]; rfl
  have hOut : ExceptionReceiptOutcome .otherSync entry final :=
    ⟨target, exc, s.regs._PC, 0, levels, hCls.symm, hElFinal, hReceipt⟩
  exact ⟨final, entry, target, exc, hFetchFinal, hEntryPC, userE.el0, levels, hCls, hElFinal,
      hReceipt, hOut⟩


end

end IsaWitness.Std.Cycle.Proof
