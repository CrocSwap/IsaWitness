/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3FetchExcElrV
import IsaWitness.Std.Kit.Memory.Internal.MpamEL0
public import IsaWitness.Std.UserView.Fetch.Internal.FetchBacking
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME

import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
public import IsaWitness.Std.Cycle.Proof.S6Exception
public import IsaWitness.Std.Cycle.Proof.S3FetchFrames
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import IsaWitness.Std.Cycle.Proof.EntrySyncEnd


import all IsaWitness.Std.Cycle.Proof.S3FetchExc
public import IsaWitness.Std.Cycle.Proof.S3FetchExc

/-!
# Fetch entries with ELR, low Z lanes and epilogue readiness (pipeline A40, modsys)

`fetchAlign_entryElrR` / `fetchFault_entryElrR`: the `…ElrV` theorems plus `CycleEpilogueReady tE`, from
`entry_epilogue_ready_at` on the actual receipt. The entry state's controls are the cycle start's
(the fetch cut keeps them). New file; the originals are unchanged.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000

public section

theorem fetchAlign_entryElrR (s : State) (hready : UserReadyCycle s)
    (hUnaligned : s.regs._PC.toNat % 4 ≠ 0) (hsync : UserView.CycleSynchronousEntryConfig s.regs)
    (hsec : NonSecureCycle s.regs) (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ (tE : State), (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .alignment s tE ∧
      tE.regs.bank_BitVec_64 (Exception.elrOf tE.regs.PSTATE.EL) = s.regs._PC ∧ (∃ t, SyncEnd tE t ∧ EdscrOk t) ∧ CycleEpilogueReady tE ∧
      ∀ i : Fin 32, (tE.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
  have hUser : Debug.UserCtx s := {
    el0 := hready.el0
    aarch64 := hready.aarch64
    aa64el0 := hready.aa64el0
    noAArch32Above := hready.noAArch32Above
    securityEncoding := hready.securityEncoding
    pmuCounters := hready.census.pmuCounters
  }
  obtain ⟨u, k, frame, hEq⟩ := UserView.fetchInstr_pcAlignment_cut s hready.el0
    hready.noAArch32Above hready.aa64el0 hready.aarch64 hready.securityEncoding
    hready.cfg.debugOff.mdscr.1 hUnaligned
  have uRegs : u.regs = UserView.cutRegs s := by first | exact frame.1 | exact frame.1.symm
  have userU : Debug.UserCtx u := UserView.userCtx_cutRegs hUser uRegs
  obtain ⟨target, entry, levels, enabled, entryRegs, entryMem, entryTags, route⟩ :=
    pcAlignmentFault_routeM u userU.el0 userU.noAArch32Above.2.2
  let exc : ExceptionRecord :=
    { (SimdAccess.syndrome u).1 with exceptype := .Exception_PCAlignment, syndrome := 0#25, vaddress := u.regs._PC }
  have entryCut : entry.regs = UserView.cutRegs s := entryRegs.trans uRegs
  have userE : Debug.UserCtx entry := userCtx_congr userU entryRegs
  have hHaltedS : haltedAt s.regs = false := haltedAt_of_off hready.cfg.debugOff
  have hfi : entry.regs.FeatureImpl = s.regs.FeatureImpl := by rw [entryCut]; rfl
  have hint : entry.regs.bank_Int = s.regs.bank_Int := by rw [entryCut]; rfl
  have hfeat : ∀ f, featureAt entry.regs f = featureAt s.regs f := fun f => by simp [featureAt, hfi]
  have ctx := UserView.Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry) userE
    (by rw [entryCut]; exact hHaltedS) (by rw [hfeat]; exact hsync.1.2.2.2.2.1)
    (by rw [hfeat]; exact hsync.2.1) target levels enabled
  have hctxI := ctx
  have quiet : Exception.CatchQuiet entry := by
    unfold Exception.CatchQuiet; rw [entryCut]; exact hready.cfg.catchQuiet
  have configuration : Exception.EntryLivenessConfig entry.regs := by
    have hl := hsync.1
    exact ⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      by
        have hsve : entry.regs.bank_Int .__max_implemented_sveveclen = s.regs.bank_Int .__max_implemented_sveveclen :=
          congrFun hint .__max_implemented_sveveclen
        have hsme : entry.regs.bank_Int .__max_implemented_smeveclen = s.regs.bank_Int .__max_implemented_smeveclen :=
          congrFun hint .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hl.2.2.2.2.2.2.2.2⟩
  have hOff : ((BitVec.toNat 0x0#4 : Nat) : Int) = 0 := rfl
  rw [hOff] at route
  obtain ⟨final, finished⟩ := Exception.takeException_el0_taken_fetchKind target exc u.regs._PC 0 entry
    ctx quiet userE.el0 configuration (Or.inl rfl) (syndrome_pavalid u)
  have hObs := (Iesb.takeException_observed target exc u.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) final finished
  have hFetchFinal : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [hEq]
    simp only [bind, EStateM.bind, route]
    rw [finished]
  have hEntryMem : entry.mem = s.mem := entryMem.trans frame.2.1
  have hEntryTags : entry.tags = s.tags := entryTags.trans frame.2.2.2.2.2.2
  have hEntryRegs : fetchEntryFp.restore s.regs entry.regs = s.regs := by
    rw [entryCut]; exact fetchEntryFp_restore_cut s.regs
  have hElr : final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = s.regs._PC := by
    obtain ⟨q, d, _, helr, _, hps, _⟩ := hObs.2
    have hEL : final.regs.PSTATE.EL = target := by
      simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
    rw [hEL, helr, show u.regs._PC = (UserView.cutRegs s)._PC from congrArg Regs._PC uRegs]
    rfl
  have hReady : CycleEpilogueReady final := by
    have h32E : Regime.noAArch32Above entry.regs := by rw [entryCut]; exact hready.noAArch32Above
    have h64E : featureAt entry.regs .FEAT_AA64EL0 = true := by rw [hfeat]; exact hready.aa64el0
    refine UserView.entry_epilogue_ready_at hObs.2 (levels.imp id Or.inl) (by rw [hfeat]; exact hsec.1) ?_ ?_
      h32E h64E ?_ ?_ ?_
    · rw [entryCut]; exact hsec.2.1
    · rw [entryCut]; exact hsec.2.2
    · intro h2
      have known := Mem.el2_run entry.regs h32E h64E entry rfl
      have q := Regime.el2Enabled_run entry
      rw [enabled h2] at q
      exact (EStateM.Result.ok.inj (known.symm.trans q)).1
    · rw [entryCut]; exact hready.cfg.debugOff.mdscr.1
    · rw [entryCut]; exact hready.cfg.debugOff.speIdle
  exact ⟨final, hFetchFinal, excFrom_of_entry .alignment target levels exc u.regs._PC 0 s entry final
    ctx quiet finished hObs.2 rfl rfl rfl hready.aarch64 hEntryRegs hEntryMem hEntryTags, hElr,
    Cycle.Proof.entry_syncEnd_from target levels exc u.regs._PC 0 s entry final ctx quiet finished
      hEntryRegs hready.cfg.debugOff.speIdle hready.cfg.debugOff.mdscr.1 hsec hready.noAArch32Above
      hready.aa64el0 enabled hIT (edscr_of_ready s hready), hReady,
    vlow_of_entry hctxI quiet finished (fun i => z_of_restore i (fetchEntryFp_noZ i) hEntryRegs)⟩


theorem fetchFault_entryElrR (s : State) (hready : UserReadyCycle s) (scope : FetchScope s) (c : Translate.Cfg)
    (hcfg : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noUpd : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ k l, alt.outcome = .fault k l → alt.update = none)
    (hsync : CycleSynchronousEntryConfig s.regs)
    (hsec : NonSecureCycle s.regs) (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ (tE : State), (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .instrAbort s tE ∧
      tE.regs.bank_BitVec_64 (Exception.elrOf tE.regs.PSTATE.EL) = s.regs._PC ∧ (∃ t, SyncEnd tE t ∧ EdscrOk t) ∧ CycleEpilogueReady tE ∧
      ∀ i : Fin 32, (tE.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
  have hUser : Debug.UserCtx s := {
    el0 := hready.el0
    aarch64 := hready.aarch64
    aa64el0 := hready.aa64el0
    noAArch32Above := hready.noAArch32Above
    securityEncoding := hready.securityEncoding
    pmuCounters := hready.census.pmuCounters
  }
  obtain ⟨ad, beforeAbort, tail, shape, access, ctxAbort, hAbortMem, hAbortTags, gp, hAbortRegs, hFetchEq⟩ :=
    UserView.fetchAbortCutM s scope c hcfg allFaults hUser hsync.2.2 noUpd
  have hAbortPC : beforeAbort.regs._PC = s.regs._PC := by
    rw [hAbortRegs]; cases gp <;> rfl
  have hHaltedS : haltedAt s.regs = false := haltedAt_of_off hready.cfg.debugOff
  have hHaltedAbort : haltedAt beforeAbort.regs = false := by
    rw [hAbortRegs]; cases gp <;> exact hHaltedS
  have hQuietAbort : Exception.CatchQuiet beforeAbort := by
    unfold Exception.CatchQuiet; rw [hAbortRegs]; cases gp <;> exact hready.cfg.catchQuiet
  have hLivenessAbort : Exception.EntryLivenessConfig beforeAbort.regs := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hAbortRegs]; cases gp <;> rfl
    have hint : beforeAbort.regs.bank_Int = s.regs.bank_Int := by rw [hAbortRegs]; cases gp <;> rfl
    have hfeat : ∀ f, featureAt beforeAbort.regs f = featureAt s.regs f := fun f => by simp [featureAt, hfi]
    have hl := hsync.1
    exact ⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      by
        have hsve : beforeAbort.regs.bank_Int .__max_implemented_sveveclen = s.regs.bank_Int .__max_implemented_sveveclen :=
          congrFun hint .__max_implemented_sveveclen
        have hsme : beforeAbort.regs.bank_Int .__max_implemented_smeveclen = s.regs.bank_Int .__max_implemented_smeveclen :=
          congrFun hint .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hl.2.2.2.2.2.2.2.2⟩
  have hNoRmeAbort : featureAt beforeAbort.regs .FEAT_RME = false := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hAbortRegs]; cases gp <;> rfl
    simp [featureAt, hfi]; exact hsync.1.2.2.2.2.1
  have hNoTmeAbort : featureAt beforeAbort.regs .FEAT_TME = false := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hAbortRegs]; cases gp <;> rfl
    simp [featureAt, hfi]; exact hsync.2.1
  have hNoPfarAbort : featureAt beforeAbort.regs .FEAT_PFAR = false := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hAbortRegs]; cases gp <;> rfl
    simp [featureAt, hfi]; exact hsync.1.2.2.2.2.2.1
  obtain ⟨u, hDebug, uRegs, uMem, uTags, _⟩ := rq_isDebugException beforeAbort ad.fault shape beforeAbort (same_refl' beforeAbort)
  have hKind : (ad.fault.access.acctype == .AccessType_IFETCH) = true := by rw [access]; rfl
  have hGpc : (ad.fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [shape.noGpc]; rfl
  have hRoute : AArch64_Abort s.regs._PC ad.fault beforeAbort =
      instructionAbortRoute AArch64_TakeException s.regs._PC ad.fault u := by
    rw [← fetchAbortRoute_agrees]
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
  obtain ⟨entry, hLog, logRegs, logMem, logTags⟩ : ∃ out, take_exception (some ad.fault) tPre = .ok () out ∧
      out.regs = tPre.regs ∧ out.mem = tPre.mem ∧ out.tags = tPre.tags := ⟨_, rfl, rfl, rfl, rfl⟩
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
  have ctx := UserView.Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry)
    (userCtx_congr userU entryRegs) (by rwa [entryFrame])
    (by rwa [entryFrame]) (by rwa [entryFrame]) target targetLevels
    (fun is2 => (Exception.el2Enabled_congr u entry entryRegs userU.noAArch32Above.2.2).trans (targetEnabled is2))
  have entryQuiet : Exception.CatchQuiet entry := by
    unfold Exception.CatchQuiet at *; rwa [entryFrame]
  have configuration : Exception.EntryLivenessConfig entry.regs := by rwa [entryFrame]
  have kind : Exception.EntryLivenessKind rec.exceptype := by
    rw [rKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have length : Exception.EntryReportReadsLength rec.exceptype → entry.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [rKind, entryReportReadsLength_iff]
    simp
  have hUPC : u.regs._PC = s.regs._PC := (congrArg Regs._PC uRegs).trans hAbortPC
  obtain ⟨final, finished⟩ := takeException_el0_taken target rec u.regs._PC 0 entry ctx entryQuiet
    (by rw [entryRegs]; exact userU.el0) configuration (.intro kind length rPa)
  have hObs := (Iesb.takeException_observed target rec u.regs._PC 0 entry ctx entryQuiet).2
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
  have hEntryMem : entry.mem = s.mem := logMem.trans (ts.2.1.trans (uMem.trans hAbortMem))
  have hEntryTags : entry.tags = s.tags := logTags.trans (ts.2.2.1.trans (uTags.trans hAbortTags))
  have hEntryRegs : fetchEntryFp.restore s.regs entry.regs = s.regs := by
    rw [entryFrame, hAbortRegs]
    cases gp
    · exact fetchEntryFp_restore_cut s.regs
    · exact fetchEntryFp_restore_igp _ s.regs
  have hrunF : AArch64_TakeException target rec s.regs._PC 0 entry =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [← hUPC]; exact finished
  have hReady : CycleEpilogueReady final := by
    have eR : entry.regs = beforeAbort.regs := entryFrame
    have h32E : Regime.noAArch32Above entry.regs := by
      rw [eR, hAbortRegs]; cases gp <;> exact hready.noAArch32Above
    have h64E : featureAt entry.regs .FEAT_AA64EL0 = true := by
      rw [eR, hAbortRegs]; cases gp <;> exact hready.aa64el0
    refine UserView.entry_epilogue_ready_at hReceipt (targetLevels.imp id Or.inl) ?_ ?_ ?_ h32E h64E ?_ ?_ ?_
    · rw [eR, hAbortRegs]; cases gp <;> exact hsec.1
    · rw [eR, hAbortRegs]; cases gp <;> exact hsec.2.1
    · rw [eR, hAbortRegs]; cases gp <;> exact hsec.2.2
    · intro h2
      have known := Mem.el2_run entry.regs h32E h64E entry rfl
      have q := Regime.el2Enabled_run entry
      rw [(Exception.el2Enabled_congr u entry entryRegs userU.noAArch32Above.2.2).trans (targetEnabled h2)] at q
      exact (EStateM.Result.ok.inj (known.symm.trans q)).1
    · rw [eR, hAbortRegs]; cases gp <;> exact hready.cfg.debugOff.mdscr.1
    · rw [eR, hAbortRegs]; cases gp <;> exact hready.cfg.debugOff.speIdle
  refine ⟨final, hFetchFinal, excFrom_of_entry .instrAbort target targetLevels rec s.regs._PC 0 s entry final
    ctx entryQuiet hrunF hReceipt hCls.symm (by rw [reports, rKind]; rfl) (by rw [rKind]; rfl) hready.aarch64
    hEntryRegs hEntryMem hEntryTags, ?_, ?_, hReady, ?_⟩
  · obtain ⟨q, d, _, helr, _⟩ := hReceipt
    rw [hElFinal]; exact helr
  · exact Cycle.Proof.entry_syncEnd_from target targetLevels rec s.regs._PC 0 s entry final ctx entryQuiet hrunF
      hEntryRegs hready.cfg.debugOff.speIdle hready.cfg.debugOff.mdscr.1 hsec hready.noAArch32Above
      hready.aa64el0
      (fun is2 => (Exception.el2Enabled_congr u entry entryRegs userU.noAArch32Above.2.2).trans (targetEnabled is2))
      hIT (edscr_of_ready s hready)
  · exact vlow_of_entry ctx entryQuiet hrunF (fun i => z_of_restore i (fetchEntryFp_noZ i) hEntryRegs)


end

end IsaWitness.Std.Cycle.Proof
