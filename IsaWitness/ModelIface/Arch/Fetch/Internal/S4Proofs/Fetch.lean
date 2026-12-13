/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchRegs
public import IsaWitness.ModelIface.Arch.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchData
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchPrelude
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortTarget
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.TranslateFault
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchCongr

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

-- CORE: compose the exact EL0 A64 fetch through its actual translation cut.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof FetchCongr
open IsaWitness.Std.Kit.Closure.WKeep

private theorem fetchWord_prefix {s t : State} {va : BitVec 64} {c : Cfg} {pa : Nat}
    {u : Option LeafUpdate} (hs : cfgAt s va = some c) (ht : cfgAt t va = some c)
    (mem : t.mem = s.mem) (aligned : va.toNat % 4 = 0)
    (ok : okResult (translate c (memOf s) fetchAccess va) = some (pa, u)) :
    fetchWord? t va = fetchWord? s va := by
  have raw : memOf t = memOf s := by unfold memOf; rw [mem]
  have translated : okResult (translate c (memOf t) fetchAccess va) = some (pa, u) := by rwa [raw]
  have lane (i : Nat) (hi : i < 4) :
      el0FetchByte? t (va + BitVec.ofNat 64 i) = el0FetchByte? s (va + BitVec.ofNat 64 i) := by
    have ct := (fetchWord_translateLane t va c ht aligned pa u translated i hi).1
    have cs := (fetchWord_translateLane s va c hs aligned pa u ok i hi).1
    unfold el0FetchByte?
    simp only [ct, cs, raw, mem]
  have zero : el0FetchByte? t va = el0FetchByte? s va := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using lane 0 (by decide)
  unfold fetchWord?
  rw [zero]
  have one : el0FetchByte? t (va + 1) = el0FetchByte? s (va + 1) := lane 1 (by decide)
  have two : el0FetchByte? t (va + 2) = el0FetchByte? s (va + 2) := lane 2 (by decide)
  have three : el0FetchByte? t (va + 3) = el0FetchByte? s (va + 3) := lane 3 (by decide)
  rw [one, two, three]

private def cutState (s : State) : State :=
  W Register.__InstructionStep false (W Register.BTypeCompatible false s)

private theorem runVal_cut {α : Type} {p : SailM α}
    (btype : BtypeKeep p) (step : StepKeep p) (s : State) :
    runVal p (cutState s) = runVal p s := by
  unfold cutState
  rw [runVal_write ((StepKeep.iff p).1 step), runVal_write ((BtypeKeep.iff p).1 btype)]

theorem scope_cut [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = cutRegs s) (mem : t.mem = s.mem) :
    InScope t va acc c := by
  let base : State := { t with regs := s.regs }
  have b : InScope base va acc c := inScope_same_regs_mem scope rfl mem
  have ht : t = cutState base := by
    change t = { t with regs := cutRegs s }
    rw [← regs]
  rw [ht]
  refine {
    cfg := by unfold cutState; rw [cfgAt_Step, cfgAt_Btype, b.cfg]
    el0 := b.el0
    nonsecure := b.nonsecure
    kind := b.kind
    plain := b.plain
    s1on := (runVal_cut ((BtypeKeep.iff _).2 (keep_AArch64_S1Enabled _ _).1)
      ((StepKeep.iff _).2 (keep_AArch64_S1Enabled _ _).2) base).trans b.s1on
    execEL0 := b.execEL0
    aarch64 := b.aarch64
    aa64el0 := b.aa64el0
    noA32 := b.noA32
    curSS := (runVal_cut ((BtypeKeep.iff _).2 (keep_CurrentSecurityState _).1)
      ((StepKeep.iff _).2 (keep_CurrentSecurityState _).2) base).trans b.curSS
    noSPE := b.noSPE
    debugQuiet := by
      have debug := runVal_cut ((BtypeKeep.iff _).2 (keep_AArch64_GenerateDebugExceptions ()).1)
        ((StepKeep.iff _).2 (keep_AArch64_GenerateDebugExceptions ()).2) base
      have halt := runVal_cut ((BtypeKeep.iff _).2 (keep_HaltOnBreakpointOrWatchpoint ()).1)
        ((StepKeep.iff _).2 (keep_HaltOnBreakpointOrWatchpoint ()).2) base
      rw [debug, halt]
      exact b.debugQuiet
    descMem := b.descMem }

/-- `FetchScope` without its `PSTATE.SS` premise (D819 H2: the fetch proof never reads it). -/
private theorem FetchScope.toNS {s : State} (sc : FetchScope s) : FetchScopeNS s :=
  { el0 := sc.ready.el0, aarch64 := sc.ready.aarch64, legal := sc.ready.legal,
    aligned := sc.ready.aligned, softwareStepOff := sc.softwareStepOff, scope := sc.scope }

private theorem fetch_cut_of_scope
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] (equiv : TranslateEquiv)
    (s : State) (sc : FetchScopeNS s) (word : BitVec 32)
    (view : fetchWord? s s.regs._PC = some word) :
    ∃ (t : State) (c : Cfg) (pa : Nat) (u : Option LeafUpdate),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t ∧
      cfgAt s s.regs._PC = some c ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      t.regs = fetchRegs s s.regs._PC ∧ t.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨acc, c, descriptor, scope⟩ := sc.scope
  obtain ⟨actualAcc, created, create, hacc, descFrame, fetch, tag, transaction⟩ :=
    ifetchAcc_run descriptor
  subst actualAcc
  obtain ⟨valid, nonsecure⟩ := scope_security scope
  obtain ⟨pa, u, _, _, _, _, ok, _, _, _, _, _, _⟩ :=
    fetchWord_physBytes s s.regs._PC c scope.cfg sc.aligned word view
  let afterBit : State := { created with regs := Register.BTypeCompatible.set false created.regs }
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  have step := checkSoftwareStep_off afterBit
    (by rw [regsBit]; exact sc.el0)
    (by rw [regsBit]; exact scope.noA32)
    (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact nonsecure)
    (by rw [regsBit]; exact sc.softwareStepOff)
  have read := Runs.mono step fun _ afterStep frame => show
    afterStep.regs.PSTATE.nRW = 0#1 ∧ afterStep.regs._PC = s.regs._PC ∧
    Runs (AArch64_MemSingle_read s.regs._PC 4 acc true) afterStep
      (fun w t => w = word ∧ t.regs = fetchRegs s s.regs._PC ∧
        t.mem = applyUpdate c.ee s.mem u ∧ t.regs.PSTATE.IL = 0#1) from by
    have regsCut : afterStep.regs = cutRegs s := by
      rw [frame.1, cutRegs]
      exact congrArg (Register.__InstructionStep.set false) regsBit
    have memCut : afterStep.mem = s.mem := frame.2.1.trans descFrame.2.1
    have memRun := fetchMemory_of_translate afterStep s.regs._PC acc sc.aligned tag
        transaction word
      (fetchRegs s s.regs._PC) (applyUpdate c.ee s.mem u) (by
        intro atTranslate f
        have atRegs : atTranslate.regs = cutRegs s := f.1.trans regsCut
        have atMem : atTranslate.mem = s.mem := f.2.1.trans memCut
        have cut := scope_cut scope atRegs atMem
        have atView : fetchWord? atTranslate s.regs._PC = some word :=
          (fetchWord_prefix scope.cfg cut.cfg atMem sc.aligned ok).trans view
        obtain ⟨otherPa, otherU, address, tr, selected, eqRun, nf, off, finalRegs, finalMem,
                readPhys⟩ :=
          fetchTranslate_of_equiv equiv atTranslate s.regs._PC acc c cut fetch sc.aligned word
              atView
        have raw : memOf atTranslate = memOf s := by unfold memOf; rw [atMem]
        rw [raw, ok] at selected
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
        have guarded : fetchGuarded atTranslate s.regs._PC = fetchGuarded s s.regs._PC := by
          unfold fetchGuarded el0FetchGuarded?
          simp only [cut.cfg, scope.cfg, raw]
        have regOut : tr.regs = fetchRegs s s.regs._PC := by
          rw [finalRegs, guarded, atRegs]
          rfl
        have memOut : tr.mem = applyUpdate c.ee s.mem u := by rwa [atMem] at finalMem
        exact ⟨address, tr, eqRun, nf, off, fun v fv =>
          Runs.mono (readPhys v fv) fun _ _ h => ⟨h.1, h.2.1.trans regOut, h.2.2.trans memOut⟩⟩)
    refine ⟨by rw [regsCut]; exact sc.aarch64, by rw [regsCut]; rfl, ?_⟩
    exact Runs.mono memRun fun w t h => ⟨h.1, h.2.1, h.2.2, by rw [h.2.1]; exact sc.legal⟩
  obtain ⟨_, t, eqRun, enc, regs, mem⟩ :=
    fetchInstr_of_parts s sc.aligned acc created create word _ _ read
  exact ⟨t, c, pa, u, enc ▸ eqRun, scope.cfg, ok, regs, mem⟩

/-- The successful A64 fetch producer follows from the translation equivalence.
The fetch's register writes and the selected leaf store are exact. -/
theorem fetchProducer_of_translateEquiv
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (equiv : TranslateEquiv) : FetchProducer := by
  intro s scope word view
  exact fetch_cut_of_scope equiv s (FetchScope.toNS scope) word view

/-- The scoped A64 fetch producer for the frozen Sail model. -/
theorem fetchProducer
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] : FetchProducer :=
  fetchProducer_of_translateEquiv Translate.Proof.translateEquiv

/-- `FetchProducer` over `FetchScopeNS` (D819 H2), from the same proof. -/
theorem fetchProducerNS_of_translateEquiv
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (equiv : TranslateEquiv) : FetchProducerNS := by
  intro s scope word view
  exact fetch_cut_of_scope equiv s scope word view

/-- The scoped A64 fetch producer over `FetchScopeNS`, for the frozen Sail model. -/
theorem fetchProducerNS
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] : FetchProducerNS :=
  fetchProducerNS_of_translateEquiv Translate.Proof.translateEquiv

/-- A successful fetch preserves EL0 data bytes at addresses satisfying the leaf-store locality
    witness. -/
theorem fetch_projMem [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {s t : State} {va : BitVec 64} {c : Cfg} {u : Option LeafUpdate}
    (scope : FetchScope s) (regs : t.regs = fetchRegs s s.regs._PC)
    (mem : t.mem = applyUpdate c.ee s.mem u) (locality : FetchReadLocal s va u) :
    projMem t va = projMem s va := by
  obtain ⟨_, _, _, inScope⟩ := scope.scope
  let base : State := { t with regs := s.regs }
  have eqState : t = W Register.InGuardedPage (fetchGuarded s s.regs._PC) (cutState base) := by
    change t = { t with regs := fetchRegs s s.regs._PC }
    rw [← regs]
  have config : cfgAt t va = cfgAt s va := by
    rw [eqState, cfgAt_Igp, cutState, cfgAt_Step, cfgAt_Btype]
    exact cfgAt_ns_eq_of_regs (scope_nonsecure_eval inScope) rfl
  exact projMem_fetch_update config mem locality

/-- The successful fetch returns the projected word and records its defined guarded-page bit. -/
theorem fetch_word_and_guarded
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (equiv : TranslateEquiv) {s : State} (scope : FetchScopeNS s)
    {word : BitVec 32} (view : fetchWord? s s.regs._PC = some word) :
    ∃ t, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t ∧
      el0FetchGuarded? s s.regs._PC = some (Register.InGuardedPage.get t.regs) := by
  obtain ⟨t, c, pa, u, eqRun, config, chosen, regs, _⟩ :=
    fetchProducerNS_of_translateEquiv equiv s scope word view
  obtain ⟨_, _, gp, one⟩ := okResult_singleton _ pa u chosen
  have defined : el0FetchGuarded? s s.regs._PC = some gp := by
    unfold el0FetchGuarded?
    simp only [config, Option.bind_eq_bind, Option.bind_some, okGuarded, one]
  have write : (Register.InGuardedPage.get t.regs) = gp := by
    rw [regs]
    change fetchGuarded s s.regs._PC = gp
    simp only [fetchGuarded, defined, Option.getD_some]
  exact ⟨t, eqRun, defined.trans (congrArg some write.symm)⟩



theorem ifetchKind {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess) :
    acc.acctype = .AccessType_IFETCH := by
  have fetch := congrArg Access.fetch access
  change (acc.acctype == .AccessType_IFETCH) = true at fetch
  cases kind : acc.acctype
  all_goals first | rfl | (rw [kind] at fetch; cases fetch)

theorem userCtx_cutRegs {s t : State} (context : Debug.UserCtx s) (regs : t.regs = cutRegs s) :
    Debug.UserCtx t := by
  constructor
  · rw [regs]; exact context.el0
  · rw [regs]; exact context.aarch64
  · rw [regs]; exact context.noAArch32Above
  · rw [regs]; exact context.securityEncoding
  · rw [regs]; exact context.aa64el0
  · rw [regs]; exact context.pmuCounters

theorem leafBase_abort_inputs {t : State} (acc : AccessDescriptor) (result : Result)
    (context : Debug.UserCtx t) (nv2 : featureAt t.regs .FEAT_NV2 = false) :
    Debug.UserCtx (leafBase acc result t) ∧ featureAt (leafBase acc result t).regs .FEAT_NV2 = false
        ∧
      (leafBase acc result t).regs._PC = t.regs._PC := by
  unfold leafBase
  split
  · unfold regsAt
    split
    · exact ⟨⟨context.el0, context.aarch64, context.noAArch32Above, context.securityEncoding,
        context.aa64el0, context.pmuCounters⟩, nv2, rfl⟩
    · exact ⟨context, nv2, rfl⟩
  · exact ⟨context, nv2, rfl⟩

private theorem leafBase_btt (acc : AccessDescriptor) (result : Result) (s : State) :
    (leafBase acc result s).regs.Branchtypetaken = s.regs.Branchtypetaken := by
  unfold leafBase
  split
  · unfold regsAt
    split <;> rfl
  · rfl

set_option maxHeartbeats 2000000 in
/-- The faulting fetch preserves AArch64 mode and the branch type up to
the model's routed exception entry. -/
theorem fetch_abort_handoff_framed
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (s : State) (scope : FetchScope s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (context : Debug.UserCtx s) (nv2Off : featureAt s.regs .FEAT_NV2 = false) :
    ∃ (ad : AddressDescriptor) (beforeAbort beforeEntry : State) (record : ExceptionRecord)
      (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Exception.Drive.Same beforeAbort beforeEntry ∧ beforeAbort.regs._PC = s.regs._PC ∧
      beforeEntry.regs.PSTATE.nRW = 0#1 ∧ beforeEntry.regs.Branchtypetaken = s.regs.Branchtypetaken
          ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        ((take_exception (some ad.fault) >>= fun _ =>
          AArch64_TakeException (Exception.abortTarget (el2Enabled beforeAbort).1
            ((Register.HCR_EL2.get beforeAbort.regs).getLsbD 27)
                false) record s.regs._PC 0) >>= tail)
          beforeEntry := by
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
      t.regs.Branchtypetaken = s.regs.Branchtypetaken
  have read := Runs.mono step fun _ afterStep frame => show
    afterStep.regs.PSTATE.nRW = 0#1 ∧ afterStep.regs._PC = s.regs._PC ∧
    (∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (BitVec 32)),
      Q ad cut ∧ AArch64_MemSingle_read s.regs._PC 4 acc true afterStep =
        (AArch64_Abort s.regs._PC ad.fault >>= tail) cut) from by
    have regsCut : afterStep.regs = cutRegs s := by
      rw [frame.1, cutRegs]
      exact congrArg (Register.__InstructionStep.set false) regsBit
    have memCut : afterStep.mem = s.mem := frame.2.1.trans descFrame.2.1
    refine ⟨by rw [regsCut]; exact scope.ready.aarch64, by rw [regsCut]; rfl, ?_⟩
    apply fetchMemory_abort_of_translate _ _ _ scope.ready.aligned tag Q
    intro atTranslate frame
    have atRegs : atTranslate.regs = cutRegs s := frame.1.trans regsCut
    have atMem : atTranslate.mem = s.mem := frame.2.1.trans memCut
    have cut := scope_cut initialScope atRegs atMem
    obtain ⟨ad, t, translated, alt, member, _, agree, walk, _, shape⟩ :=
      Exception.translateAddress_with_fault_shape cut true 4
    have raw : memOf atTranslate = memOf s := by unfold memOf; rw [atMem]
    obtain ⟨kind, level, outcome⟩ := allFaults alt (by simpa only [raw, fetch] using member)
    rw [outcome] at agree
    simp only [Agrees] at agree
    have fault : IsFault ad = true := by
      rw [IsFault, agree.2.1]
      cases kind <;> rfl
    have out := shape fault
    obtain ⟨ctxLeaf, nv2Leaf, pcLeaf⟩ := leafBase_abort_inputs acc
      (translate c (memOf atTranslate) (accessOf acc true) s.regs._PC)
      (userCtx_cutRegs context atRegs) (by rw [atRegs]; exact nv2Off)
    exact ⟨ad, t, translated, fault, out.1, (by rw [out.2]; exact ifetchKind fetch),
      Exception.userCtx_congr ctxLeaf walk.1, walk.1.symm ▸ nv2Leaf,
      (congrArg (fun r : Regs => r._PC) walk.1).trans (pcLeaf.trans (by rw [atRegs]; rfl)),
      (congrArg Regs.Branchtypetaken walk.1).trans
        ((leafBase_btt _ _ _).trans (by rw [atRegs]; rfl))⟩
  obtain ⟨ad, beforeAbort, tail, h, fetchEq⟩ :=
    fetchInstr_abort_of_parts s scope.ready.aligned acc created create Q read
  obtain ⟨shape, access, ctx, nv2, pc, btt⟩ := h
  obtain ⟨continuation, beforeEntry, ⟨record, rfl⟩, same, abortEq⟩ :=
    Exception.abort_handoff_target s.regs._PC ad.fault beforeAbort ctx shape nv2
  have a64 : beforeEntry.regs.PSTATE.nRW = 0#1 := by rw [same.1]; exact ctx.aarch64
  have branch : beforeEntry.regs.Branchtypetaken = s.regs.Branchtypetaken := by rw [same.1]; exact
      btt
  refine ⟨ad, beforeAbort, beforeEntry, record, tail, shape, access, same, pc, a64, branch,
          fetchEq.trans ?_⟩
  simpa only [pc] using bind_eq_of_run_eq abortEq tail

set_option maxHeartbeats 2000000 in
/-- When the instruction translation selects a fault, the actual fetch hands
that record to exception entry at the model's routed level. -/
theorem fetch_abort_handoff
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (s : State) (scope : FetchScope s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (context : Debug.UserCtx s) (nv2Off : featureAt s.regs .FEAT_NV2 = false) :
    ∃ (ad : AddressDescriptor) (beforeAbort beforeEntry : State) (record : ExceptionRecord)
      (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Exception.Drive.Same beforeAbort beforeEntry ∧ beforeAbort.regs._PC = s.regs._PC ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        ((take_exception (some ad.fault) >>= fun _ =>
          AArch64_TakeException (Exception.abortTarget (el2Enabled beforeAbort).1
            ((Register.HCR_EL2.get beforeAbort.regs).getLsbD 27)
                false) record s.regs._PC 0) >>= tail)
          beforeEntry := by
  obtain ⟨ad, beforeAbort, beforeEntry, record, tail, shape, access, same, pc, _, _, fetched⟩ :=
    fetch_abort_handoff_framed s scope c config allFaults context nv2Off
  exact ⟨ad, beforeAbort, beforeEntry, record, tail, shape, access, same, pc, fetched⟩


end IsaWitness.Std.UserView
