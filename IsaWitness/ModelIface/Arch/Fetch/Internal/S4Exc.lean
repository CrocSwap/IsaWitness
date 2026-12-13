/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Fetch
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.TranslateFault
import IsaWitness.ModelIface.Arch.Exception.Internal.Walk
import IsaWitness.ModelIface.Arch.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Exception.Internal.S6Exception

@[expose] public noncomputable section
/-! PartFetch (a3) support: the fetch-abort cut of `CycleEntryNoME` with memory and tags tracked. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.ModelIface.Arch.Fetch.Internal
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal IsaWitness.ModelIface.ModelFacts
namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
open AbortHandoff.Facts.Part0
open AbortHandoff.Facts.Part1
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts
open EntryLiveness.Facts
open EntryReportRuns.Facts
open AbortTarget.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open EntryIesbObserved.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
/- NEW (SPRINT-90, D807/D808): verbatim port of v10 `Cycle/Proof/S3FetchExc`; the two fetch
entries drop their `SyncEnd` tail (the only users of `hsec`/`hIT`); missing lemmas are Facts
fields (`S4Frames`, `S4ExcFrames`, landed ArchFacts classes). -/

theorem fetchAbortCutM (s : IsaWitness.Std.State) (scope : FetchScope s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (context : Debug.UserCtx s) (nv2Off : featureAt s.regs .FEAT_NV2 = false)
    (noUpd : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ k l, alt.outcome = .fault k l → alt.update = none) :
    ∃ (ad : AddressDescriptor) (beforeAbort : State) (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Debug.UserCtx beforeAbort ∧ beforeAbort.mem = s.mem ∧ beforeAbort.tags = s.tags ∧ ∃ gp,
        beforeAbort.regs = fetchAbortRegs s gp ∧
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
          (AArch64_Abort s.regs._PC ad.fault >>= tail) beforeAbort := by
  obtain ⟨acc, actualCfg, descriptor, initialScope⟩ := scope.scope
  have sameCfg := Option.some.inj (initialScope.cfg.symm.trans config)
  subst actualCfg
  obtain ⟨actualAcc, created, create, hacc, descFrame, fetch, tag, _⟩ := ifetchAcc_run descriptor
  subst actualAcc
  obtain ⟨valid, nonsecure⟩ := scope_security initialScope
  let afterBit : State := { created with regs := Register.BTypeCompatible.set false created.regs }
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  have step := checkSoftwareStep_off afterBit
    (by rw [regsBit]; exact scope.ready.el0)
    (by rw [regsBit]; exact initialScope.noA32)
    (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact nonsecure)
    (by rw [regsBit]; exact scope.softwareStepOff)
  let Q (ad : AddressDescriptor) (t : State) :=
    Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Debug.UserCtx t ∧ featureAt t.regs .FEAT_NV2 = false ∧ t.regs._PC = s.regs._PC ∧
      t.mem = s.mem ∧ t.tags = s.tags ∧ ∃ gp, t.regs = fetchAbortRegs s gp
  have read := Runs.mono step fun _ afterStep frame => show
    afterStep.regs.PSTATE.nRW = 0#1 ∧ afterStep.regs._PC = s.regs._PC ∧
    (∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (BitVec 32)),
      Q ad cut ∧ AArch64_MemSingle_read s.regs._PC 4 acc true afterStep =
        (AArch64_Abort s.regs._PC ad.fault >>= tail) cut) from by
    have regsCut : afterStep.regs = cutRegs s := by
      rw [frame.1, cutRegs]
      exact congrArg (Register.__InstructionStep.set false) regsBit
    have memCut : afterStep.mem = s.mem := frame.2.1.trans descFrame.2.1
    have tagsCut : afterStep.tags = s.tags := frame.2.2.2.2.2.2.trans descFrame.2.2.2.2.2.2
    refine ⟨by rw [regsCut]; exact scope.ready.aarch64, by rw [regsCut]; rfl, ?_⟩
    apply S4ExcFrames.Facts.fetchMemory_abort_of_translate _ _ _ scope.ready.aligned tag Q
    intro atTranslate frame
    have atRegs : atTranslate.regs = cutRegs s := frame.1.trans regsCut
    have atMem : atTranslate.mem = s.mem := frame.2.1.trans memCut
    have atTags : atTranslate.tags = s.tags := frame.2.2.2.2.2.2.trans tagsCut
    have cut := S4ExcFrames.Facts.scope_cut initialScope atRegs atMem
    obtain ⟨ad, t, translated, alt, member, _, agree, walk, _, shape⟩ :=
      TranslateFault.Facts.translateAddress_with_fault_shape cut true 4
    have raw : memOf atTranslate = memOf s := by unfold memOf; rw [atMem]
    have member' : alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts := by
      simpa only [raw, fetch] using member
    obtain ⟨kind, level, outcome⟩ := allFaults alt member'
    have hupd : alt.update = none := noUpd alt member' kind level outcome
    have lbMem : (leafBase acc (translate c (memOf atTranslate) (accessOf acc true) s.regs._PC)
        atTranslate).mem =
        atTranslate.mem := by
      unfold leafBase; split
      · unfold regsAt; split <;> rfl
      · rfl
    have lbTags : (leafBase acc (translate c (memOf atTranslate) (accessOf acc true) s.regs._PC)
        atTranslate).tags =
        atTranslate.tags := by
      unfold leafBase; split
      · unfold regsAt; split <;> rfl
      · rfl
    have tMem : t.mem = s.mem := by
      rw [walk.2.1, hupd, lbMem, atMem]; rfl
    have tTags : t.tags = s.tags := walk.2.2.2.2.2.2.trans (lbTags.trans atTags)
    rw [outcome] at agree
    simp only [Agrees] at agree
    have fault : IsFault ad = true := by
      rw [IsFault, agree.2.1]
      cases kind <;> rfl
    have out := shape fault
    obtain ⟨ctxLeaf, nv2Leaf, pcLeaf⟩ := S4ExcFrames.Facts.leafBase_abort_inputs acc
      (translate c (memOf atTranslate) (accessOf acc true) s.regs._PC)
      (S4Frames.Facts.userCtx_cutRegs context atRegs) (by rw [atRegs]; exact nv2Off)
    refine ⟨ad, t, translated, fault, out.1, (by
        rw [out.2]; exact S4ExcFrames.Facts.ifetchKind fetch),
      AbortHandoff.Facts.Part0.userCtx_congr ctxLeaf walk.1, walk.1.symm ▸ nv2Leaf,
      (congrArg (fun r : Regs => r._PC) walk.1).trans (pcLeaf.trans (by rw [atRegs]; rfl)),
      tMem, tTags, ?_⟩
    rw [walk.1]
    unfold leafBase
    split
    · unfold regsAt
      split
      · unfold igp
        rw [atRegs]
        exact ⟨some _, rfl⟩
      · rw [atRegs]
        exact ⟨none, rfl⟩
    · rw [atRegs]
      exact ⟨none, rfl⟩
  obtain ⟨ad, beforeAbort, tail, facts, fetchEq⟩ :=
    S4ExcFrames.Facts.fetchInstr_abort_of_parts s scope.ready.aligned acc created create Q read
  obtain ⟨shape, access, ctx, _, _, hm, ht, gp, regs⟩ := facts
  exact ⟨ad, beforeAbort, tail, shape, access, ctx, hm, ht, gp, regs, fetchEq⟩

end IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
open AbortHandoff.Facts.Part0
open AbortHandoff.Facts.Part1
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts
open EntryLiveness.Facts
open EntryReportRuns.Facts
open AbortTarget.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open EntryIesbObserved.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Assemble an `ExceptionOutcomeFrom fetchEntryFp` from an observed entry whose entry state agrees
with `s4` off
the fetch prelude's writes (via `S4ExcFrames.Facts.receipt_transport`), with the S6 FAR conjunct. -/
theorem excFrom_of_entry (cls : ExceptionClass) (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s4 entry tE : State)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry)
    (hrun : AArch64_TakeException el rec ret off entry = .error (.User (.Error_ExceptionTaken ()))
        tE)
    (hR : Iesb.Receipt Iesb.entrySub el rec ret off entry tE)
    (hcls : cls = ExceptionClass.ofException rec.exceptype)
    (hrep : reports rec = true) (hfar : reportsFar rec.exceptype = true)
    (ha64 : s4.regs.PSTATE.nRW = 0#1)
    (hregs : fetchEntryFp.restore s4.regs entry.regs = s4.regs) (hmem : entry.mem = s4.mem)
    (htags : entry.tags = s4.tags) :
    ExceptionOutcomeFrom fetchEntryFp cls s4 tE := by
  have hne : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  have hEL : tE.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hR
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  unfold ExceptionOutcomeFrom
  refine ⟨el, rec, ret, off, hel.elim .inl (fun h => .inr (.inl h)), hcls, hEL,
    S4ExcFrames.Facts.receipt_transport fetchEntryFp (by
        rw [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts.entryInertLocs_eq]; decide)
        el rec ret off hne s4 entry tE ha64 hregs hmem htags hR, ?_⟩
  intro _
  have hf := (IsaWitness.Std.Cycle.Proof.s6_exceptionEntry_far el hel rec ret off entry ctx quiet _
      tE hrun).1 hrep hfar
  rcases hel with rfl | rfl <;> exact hf

/-- The kernel-maintained EDSCR status of a ready cycle state, in `EdscrOk` form. -/
theorem edscr_of_ready (s : State) (hready : UserReadyCycle s) :
    (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  rcases hready.cfg.software.edscrNonDebug with h | h <;> simp only [Atom.holds, beq_iff_eq] at h
  · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
    rw [h]; decide
  · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
    rw [h]; decide

/-- The faulting fetch at `s` (S4 fault proof) with the entry state exposed: its registers are `s`'s
up to the
fetch prelude's writes, memory and tags are `s`'s. -/
theorem fetchFault_entry (s : State) (hready : UserReadyCycle s) (scope : FetchScope s) (c :
    Translate.Cfg)
    (hcfg : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noUpd : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ k l, alt.outcome = .fault k l → alt.update = none)
    (hsync : CycleSynchronousEntryConfig s.regs) :
    ∃ (tE : State), (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .instrAbort s tE := by
  have hUser : Debug.UserCtx s := {
    el0 := hready.el0
    aarch64 := hready.aarch64
    aa64el0 := hready.aa64el0
    noAArch32Above := hready.noAArch32Above
    securityEncoding := hready.securityEncoding
    pmuCounters := hready.census.pmuCounters
  }
  obtain ⟨ad, beforeAbort, tail, shape, access, ctxAbort, hAbortMem, hAbortTags, gp, hAbortRegs,
      hFetchEq⟩ :=
    fetchAbortCutM s scope c hcfg allFaults hUser hsync.2.2 noUpd
  have hAbortPC : beforeAbort.regs._PC = s.regs._PC := by
    rw [hAbortRegs]; cases gp <;> rfl
  have hHaltedS : haltedAt s.regs = false := S4Frames.Facts.haltedAt_of_off hready.cfg.debugOff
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
  obtain ⟨u, hDebug, uRegs, uMem, uTags, _⟩ := rq_isDebugException beforeAbort ad.fault shape
      beforeAbort (same_refl' beforeAbort)
  have hKind : (ad.fault.access.acctype == .AccessType_IFETCH) = true := by rw [access]; rfl
  have hGpc : (ad.fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [shape.noGpc]; rfl
  have hRoute : AArch64_Abort s.regs._PC ad.fault beforeAbort =
      instructionAbortRoute AArch64_TakeException s.regs._PC ad.fault u := by
    rw [← S4Frames.Facts.fetchAbortRoute_agrees]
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
  obtain ⟨entry, hLog, logRegs, logMem, logTags⟩ : ∃ out, take_exception (some ad.fault) tPre = .ok
      () out ∧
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
  have ctx := S4Frames.Facts.exceptionEntry_ctx_of_halted entry entry (same_refl' entry)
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
  have hEntryMem : entry.mem = s.mem := logMem.trans (ts.2.1.trans (uMem.trans hAbortMem))
  have hEntryTags : entry.tags = s.tags := logTags.trans (ts.2.2.1.trans (uTags.trans hAbortTags))
  have hEntryRegs : fetchEntryFp.restore s.regs entry.regs = s.regs := by
    rw [entryFrame, hAbortRegs]
    cases gp
    · exact S4ExcFrames.Facts.fetchEntryFp_restore_cut s.regs
    · exact S4ExcFrames.Facts.fetchEntryFp_restore_igp _ s.regs
  have hrunF : AArch64_TakeException target rec s.regs._PC 0 entry =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [← hUPC]; exact finished
  refine ⟨final, hFetchFinal, excFrom_of_entry .instrAbort target targetLevels rec s.regs._PC 0 s
      entry final
    ctx entryQuiet hrunF hReceipt hCls.symm (by rw [reports, rKind]; rfl) (by rw [rKind]; rfl)
        hready.aarch64
    hEntryRegs hEntryMem hEntryTags⟩

source_projection_frame el2en_mt :
  (fun (_ : Unit) => EL2Enabled ()) using (fun (s : State) => (s.mem, s.tags))

private theorem syndrome_mt (u : State) :
    ((SimdAccess.syndrome u).2.mem, (SimdAccess.syndrome u).2.tags) = (u.mem, u.tags) := by
  unfold SimdAccess.syndrome; dsimp only; split <;> rfl

private theorem el2En_mt (s : State) :
    ((Regime.el2Enabled s).2.mem, (Regime.el2Enabled s).2.tags) = (s.mem, s.tags) := by
  have h := el2en_mt () s
  rw [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_run] at h
  exact h

private theorem pcAlignmentFault_routeM (u : State) (el0 : u.regs.PSTATE.EL = 0#2)
    (h3 : featureAt u.regs .FEAT_AA32EL3 = false) :
    ∃ (target : BitVec 2) (entry : State),
      (target = EL1 ∨ target = EL2) ∧ (target = EL2 → (Regime.el2Enabled entry).1 = true) ∧
      entry.regs = u.regs ∧ entry.mem = u.mem ∧ entry.tags = u.tags ∧
      AArch64_PCAlignmentFault () u =
        AArch64_TakeException target
          { (SimdAccess.syndrome u).1 with
            exceptype := .Exception_PCAlignment, syndrome := 0#25, vaddress := u.regs._PC }
          u.regs._PC ((BitVec.toNat 0x0#4 : Nat) : Int) entry := by
  let s1 := (SimdAccess.syndrome u).2
  have r1 : s1.regs = u.regs :=
      IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.syndrome_regs u
  let s2 := (Regime.el2Enabled s1).2
  have r2 : s2.regs = u.regs := (IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_regs
      s1).trans r1
  have mt2 : (s2.mem, s2.tags) = (u.mem, u.tags) := (el2En_mt s1).trans (syndrome_mt u)
  have m2 : s2.mem = u.mem := congrArg Prod.fst mt2
  have t2 : s2.tags = u.tags := congrArg Prod.snd mt2
  have e2 : (Regime.el2Enabled s2).1 = (Regime.el2Enabled s1).1 :=
    AbortHandoff.Facts.Part1.el2Enabled_congr s1 s2
        (IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_regs s1) (by
        rw [r1]; exact h3)
  have pcS1 : s1.regs._PC = u.regs._PC := by rw [r1]
  have elS1 : s1.regs.PSTATE.EL = 0#2 := by rw [r1]; exact el0
  unfold AArch64_PCAlignmentFault
  simp only [bind, EStateM.bind, thisInstrAddr_run,
      IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.exceptionSyndrome_run]
  rw [show (readReg Register.PSTATE : SailM ProcState) s1 = .ok s1.regs.PSTATE s1 from rfl]
  have cond : ((0#2 : BitVec 2).toNat >b EL1.toNat) = false := by decide
  have pcEq : (SimdAccess.syndrome u).snd.regs._PC = u.regs._PC := pcS1
  simp only [elS1, cond, Bool.false_eq_true, ite_false, pcEq]
  simp only [EStateM.bind, IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_run]
  cases hb : (Regime.el2Enabled (SimdAccess.syndrome u).2).1
  · refine ⟨EL1, s2, Or.inl rfl, (fun h => absurd h (by decide)), r2, m2, (by
      first | exact t2 | trivial), ?_⟩
    first | rfl | (simp [pure, EStateM.pure]; done) | (simp [pure, EStateM.pure]; rfl)
  · simp only [ite_true]
    have rd : (readReg Register.HCR_EL2 : SailM (BitVec 64)) (Regime.el2Enabled s1).snd =
        .ok (Register.HCR_EL2.get s2.regs) s2 := rfl
    simp only [EStateM.bind, rd, pure, EStateM.pure]
    by_cases tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s2.regs) = 1#1
    · refine ⟨EL2, s2, Or.inr rfl, (fun _ => e2.trans hb), r2, m2, (by first | exact t2 | trivial),
        ?_⟩
      have tge' : _get_HCR_EL2_Type_TGE (s2.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) = 1#1 := tge
      simp [tge']
    · refine ⟨EL1, s2, Or.inl rfl, (fun h => absurd h (by decide)), r2, m2, (by
        first | exact t2 | trivial), ?_⟩
      have tge' : ¬_get_HCR_EL2_Type_TGE (s2.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) = 1#1 :=
          tge
      simp [tge']


/-- The misaligned-PC fetch at `s` (S4 alignment proof) as an `ExceptionOutcomeFrom fetchEntryFp`.
  -/
theorem fetchAlign_entry (s : State) (hready : UserReadyCycle s)
    (hUnaligned : s.regs._PC.toNat % 4 ≠ 0) (hsync : UserView.CycleSynchronousEntryConfig s.regs) :
    ∃ (tE : State), (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .alignment s tE := by
  have hUser : Debug.UserCtx s := {
    el0 := hready.el0
    aarch64 := hready.aarch64
    aa64el0 := hready.aa64el0
    noAArch32Above := hready.noAArch32Above
    securityEncoding := hready.securityEncoding
    pmuCounters := hready.census.pmuCounters
  }
  obtain ⟨u, k, frame, hEq⟩ := S4Frames.Facts.fetchInstr_pcAlignment_cut s hready.el0
    hready.noAArch32Above hready.aa64el0 hready.aarch64 hready.securityEncoding
    hready.cfg.debugOff.mdscr.1 hUnaligned
  have uRegs : u.regs = UserView.cutRegs s := by first | exact frame.1 | exact frame.1.symm
  have userU : Debug.UserCtx u := S4Frames.Facts.userCtx_cutRegs hUser uRegs
  obtain ⟨target, entry, levels, enabled, entryRegs, entryMem, entryTags, route⟩ :=
    pcAlignmentFault_routeM u userU.el0 userU.noAArch32Above.2.2
  let exc : ExceptionRecord :=
    { (SimdAccess.syndrome u).1 with exceptype := .Exception_PCAlignment, syndrome := 0#25, vaddress
        := u.regs._PC }
  have entryCut : entry.regs = UserView.cutRegs s := entryRegs.trans uRegs
  have userE : Debug.UserCtx entry := userCtx_congr userU entryRegs
  have hHaltedS : haltedAt s.regs = false := S4Frames.Facts.haltedAt_of_off hready.cfg.debugOff
  have hfi : entry.regs.FeatureImpl = s.regs.FeatureImpl := by rw [entryCut]; rfl
  have hint : entry.regs.bank_Int = s.regs.bank_Int := by rw [entryCut]; rfl
  have hfeat : ∀ f, featureAt entry.regs f = featureAt s.regs f := fun f => by simp [featureAt, hfi]
  have ctx := S4Frames.Facts.exceptionEntry_ctx_of_halted entry entry (same_refl' entry) userE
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
  obtain ⟨final, finished⟩ := S4Frames.Facts.takeException_el0_taken_fetchKind target exc u.regs._PC
      0 entry
    ctx quiet userE.el0 configuration (Or.inl rfl) (syndrome_pavalid u)
  have hObs := (EntryIesbObserved.Facts.takeException_observed target exc u.regs._PC 0 entry ctx
      quiet).2
    (.Error_ExceptionTaken ()) final finished
  have hFetchFinal : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [hEq]
    simp only [bind, EStateM.bind, route]
    rw [finished]
  have hEntryMem : entry.mem = s.mem := entryMem.trans frame.2.1
  have hEntryTags : entry.tags = s.tags := entryTags.trans frame.2.2.2.2.2.2
  have hEntryRegs : fetchEntryFp.restore s.regs entry.regs = s.regs := by
    rw [entryCut]; exact S4ExcFrames.Facts.fetchEntryFp_restore_cut s.regs
  exact ⟨final, hFetchFinal, excFrom_of_entry .alignment target levels exc u.regs._PC 0 s entry
      final
    ctx quiet finished hObs.2 rfl rfl rfl hready.aarch64 hEntryRegs hEntryMem hEntryTags⟩


end IsaWitness.Std.Cycle.Proof
