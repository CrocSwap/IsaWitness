/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MpamIFetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MpamIFetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Step.Cycle.Internal.CyclePending
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! FetchScope can be transported across the observations preserved by the interrupt poll.
The actual descriptor may change in fields filled by Sail choices, so the proof reconstructs
it and uses only the fields that enter the translation scope. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception.Drive (Same)

namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The parts of the generated descriptor which determine the instruction translation scope. -/
structure IFetchFields (a : AccessDescriptor) : Prop where
  el : a.el = EL0
  ss : a.ss = .SS_NonSecure
  kind : a.acctype = .AccessType_IFETCH
  access : accessOf a true = fetchAccess
  plain : a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
    a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false

private theorem drawAccess (l : ChoiceLabel) (s : State) :
    ∃ a, undefined_AccessDescriptor l () s = .ok a s := by
  simp only [undefined_AccessDescriptor, undefined_AccessType, undefined_SecurityState,
    undefined_MemAtomicOp, undefined_CacheOp, undefined_CacheOpScope, undefined_CacheType,
    undefined_VARange, undefined_MPAMinfo, undefined_PARTIDspaceType,
    internal_pick_at, PreSail.internal_pick_at, bind, EStateM.bind, undefined_bool_at,
    PreSail.undefined_bool_at, undefined_bitvector_at, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, rfl⟩

theorem ifetchAcc_scoped {s : State} (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs)
    (nonsecure : security0 s.regs = .SS_NonSecure) :
    ∃ a, ifetchAcc s = some a ∧ IFetchFields a := by
  let t := bumpState 769 s
  let u := security0State t
  have ht : t.regs = s.regs := bump_regs _ _
  have hu : u.regs = s.regs := by
    change (security0State t).regs = _
    rw [security0State_eq t (ht.symm ▸ h32)]
    exact (skipState_regs _ _).trans ht
  have sec : SecurityStateAtEL EL0 t = .ok .SS_NonSecure u := by
    rw [securityStateAtEL0_run t (ht.symm ▸ h32) (ht.symm ▸ valid), ht, nonsecure]
  have mpam : GenMPAMcurEL .AccessType_IFETCH u =
      .ok (mpamIFetch0 s.regs) (skipState (mpamIFetch0Sites s.regs) u) := by
    unfold GenMPAMcurEL
    have read : (readReg Register.PSTATE : SailM ProcState) u = .ok s.regs.PSTATE u := by
      change EStateM.Result.ok u.regs.PSTATE u = _
      rw [hu]
    simp only [bind, EStateM.bind, read, hel, genMpamIFetch_run _ h32 h64 u hu valid hn]
  obtain ⟨sample, draw⟩ := drawAccess (nextLabel 769 s) t
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok s.regs.PSTATE t := by
    change EStateM.Result.ok t.regs.PSTATE t = _
    rw [ht]
  unfold ifetchAcc runVal CreateAccDescIFetch NewAccDesc
  simp only [bind, EStateM.bind, occLabel_run, show bumpState 769 s = t from rfl, draw,
    read, hel, sec, mpam, pure, EStateM.pure]
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem fetchScope_of_same {s t : State} (same : Same s t)
    (source : FetchScope s) : FetchScope t := by
  obtain ⟨acc, c, desc, scope⟩ := source.scope
  have scope' := inScope_same_regs_mem scope same.1 same.2.1
  obtain ⟨valid, nonsecure⟩ := scope_security scope
  obtain ⟨a, actual, fields⟩ := ifetchAcc_scoped scope'.execEL0 scope'.noA32 scope'.aa64el0
    scope'.aarch64 (same.1.symm ▸ valid) (same.1.symm ▸ nonsecure)
  obtain ⟨found, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run desc
  have kind : found.acctype = .AccessType_IFETCH := by
    have h := congrArg Access.fetch access
    change (found.acctype == .AccessType_IFETCH) = true at h
    cases typ : found.acctype
    all_goals first
      | rfl
      | (rw [typ] at h; change false = true at h; contradiction)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨a, c, actual, ?_⟩⟩
  · simpa only [same.1] using source.ready.el0
  · simpa only [same.1] using source.ready.aarch64
  · simpa only [same.1] using source.ready.legal
  · simpa only [same.1] using source.ready.aligned
  · simpa only [same.1] using source.ready.noStep
  · simpa only [same.1] using source.softwareStepOff
  · rw [same.1]
    exact { scope' with
      el0 := fields.el
      nonsecure := fields.ss
      kind := .inr (.inl fields.kind)
      plain := fields.plain
      s1on := by rw [fields.kind, ← kind]; exact scope'.s1on
      curSS := by rw [fields.ss, ← scope'.nonsecure]; exact scope'.curSS
      descMem := by rw [fields.access, ← access]; exact scope'.descMem }

/-- An AArch64 interrupt poll that takes no interrupt preserves the actual fetch scope. -/
theorem takePending_false_ready {req : InterruptReq} {s t : State} (ready : StepReady s)
    (scope : FetchScope s) (outcome : TakePendingInterrupts req s = .ok false t) :
    StepReady t ∧ FetchScope t := by
  have same := takePending_false_same ready.user.aarch64 outcome
  exact ⟨stepReady_of_same same ready, fetchScope_of_same same scope⟩

end IsaWitness.Std.UserView
end
