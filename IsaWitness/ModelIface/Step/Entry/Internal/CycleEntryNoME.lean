/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchBacking
public import IsaWitness.ModelIface.Step.Entry.Internal.SynchronousEntry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg5Eq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Vo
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
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly

import IsaWitness.ModelIface.Step.Fetch.Internal.Fetch
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Post5Split
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Post5Split
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchEntryLiveness
import IsaWitness.ModelIface.Step.Entry.Internal.SynchronousEntry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.IntHook
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.IntHook
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.TranslateFault
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! The execution handler and backed fetch reach architectural
outcomes and supply the controls required by the actual cycle epilogue. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime
namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof FetchCongr
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

private def fetchAbortRegs (s : IsaWitness.Std.State) (guarded : Option Bool) : Regs :=
  match guarded with
  | none => cutRegs s
  | some gp => Register.InGuardedPage.set gp (cutRegs s)

private theorem actualFetchAbortCut (s : IsaWitness.Std.State) (scope : FetchScope s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (context : Debug.UserCtx s) (nv2Off : featureAt s.regs .FEAT_NV2 = false) :
    ∃ (ad : AddressDescriptor) (beforeAbort : State) (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Debug.UserCtx beforeAbort ∧ ∃ gp,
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
      ∃ gp, t.regs = fetchAbortRegs s gp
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
    refine ⟨ad, t, translated, fault, out.1, (by rw [out.2]; exact ifetchKind fetch),
      Exception.userCtx_congr ctxLeaf walk.1, walk.1.symm ▸ nv2Leaf,
      (congrArg (fun r : Regs => r._PC) walk.1).trans (pcLeaf.trans (by rw [atRegs]; rfl)),
      ?_⟩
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
    fetchInstr_abort_of_parts s scope.ready.aligned acc created create Q read
  obtain ⟨shape, access, ctx, _, _, gp, regs⟩ := facts
  exact ⟨ad, beforeAbort, tail, shape, access, ctx, gp, regs, fetchEq⟩

end IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame
open ArmFull.Register
open IsaWitness.Std.Kit.Closure.UserOnly
open IsaWitness.Std (State)
set_option autoImplicit false

private theorem fetchAbortTaken (s : IsaWitness.Std.State) (va : BitVec 64) (fault : FaultRecord)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (cfg : EntryLivenessConfig s.regs) (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false) (noPfar : featureAt s.regs .FEAT_PFAR = false)
    (noStep : _get_MDSCR_EL1_Type_SS (MDSCR_EL1.get s.regs) = 0#1)
    (idle : SPESampleInFlight.get s.regs = false)
    (security : NonSecureCycle s.regs)
    (fetch : fault.access.acctype = .AccessType_IFETCH) (shape : TranslationFaultShape fault) :
    ∃ t, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t := by
  obtain ⟨u, hDebug, uRegs, _, _, _⟩ := rq_isDebugException s fault shape s (same_refl' s)
  have hKind : (fault.access.acctype == .AccessType_IFETCH) = true := by rw [fetch]; rfl
  have hGpc : (fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [shape.noGpc]; rfl
  have route : AArch64_Abort va fault s = instructionAbortRoute AArch64_TakeException va fault u :=
    by
    rw [← fetchAbortRoute_agrees]
    simp only [fetchAbortRoute, bind, EStateM.bind, hDebug, Bool.false_eq_true, ite_false, ite_true,
      hGpc, pure_apply, hKind]
  have userU := userCtx_congr user uRegs
  have noAsync : fault.statuscode ≠ .Fault_AsyncExternal := by
    rcases shape.code with h | h | h | h | h <;> rw [h] <;> intro he <;> cases he
  obtain ⟨Y, t, ⟨rec, b, bs, kept, rfl⟩, ts, ht⟩ :=
    instructionAbortRoute_lead AArch64_TakeException va fault u _ false _ _ shape.noGpc
        (Or.inl userU.el0)
      noAsync (rq_isExternalAbort u fault shape) (rq_dfault u) (rq_rme u)
      (rq_el2Enabled u userU.noAArch32Above.2.2) (rq_isSecondStage u fault shape)
      (fun t same => keeps_absyn _ _ _ _ t (userCtx_congr userU same.1) shape)
  obtain ⟨s', hSyn, _, _, _, _⟩ := kept
  have bRegs : b.regs = s.regs := bs.1.trans uRegs
  have bPfar : featureAt b.regs .FEAT_PFAR = false := by rwa [bRegs]
  obtain ⟨rKind, rPa⟩ := instructionAbortSyndrome_fields _ _ _ b s' rec shape bPfar hSyn
  obtain ⟨entry, hLog, logRegs⟩ : ∃ out, take_exception (some fault) t = .ok () out ∧
      out.regs = t.regs := ⟨_, rfl, rfl⟩
  let target := abortTarget (el2Enabled u).1 ((Register.HCR_EL2.get u.regs).getLsbD 27) false
  have targetLevels : target = EL1 ∨ target = EL2 := by
    unfold target abortTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have targetEnabled (atEl2 : target = EL2) : (el2Enabled u).1 = true :=
    abortTarget_el2 _ _ _ atEl2
  have entryRegs := logRegs.trans ts.1
  have ctx := exceptionEntry_ctx_of_halted entry entry (same_refl' entry)
    (userCtx_congr userU entryRegs) (by rwa [entryRegs, uRegs])
    (by rwa [entryRegs, uRegs]) (by rwa [entryRegs, uRegs]) target targetLevels
    (fun is2 => (el2Enabled_congr u entry entryRegs userU.noAArch32Above.2.2).trans
     (targetEnabled is2))
  have entryQuiet : CatchQuiet entry := by unfold CatchQuiet at *; rwa [entryRegs, uRegs]
  have configuration : EntryLivenessConfig entry.regs := by rwa [entryRegs, uRegs]
  have kind : EntryLivenessKind rec.exceptype := by rw [rKind]; exact (entryLivenessKind_iff _).2
      (by simp)
  have length : EntryReportReadsLength rec.exceptype → entry.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [rKind, entryReportReadsLength_iff]
    simp
  obtain ⟨final, finished⟩ := takeException_el0_taken target rec u.regs._PC 0 entry ctx entryQuiet
    (by rw [entryRegs]; exact userU.el0) configuration (.intro kind length rPa)
  have frame : entry.regs = s.regs := entryRegs.trans uRegs
  have entryUser := userCtx_congr user frame
  obtain ⟨_, have3, secure⟩ := security
  have receipt := ((Iesb.takeException_observed target rec u.regs._PC 0 entry ctx entryQuiet).2
    (.Error_ExceptionTaken ()) final finished).2
  have entryEL2 (at2 : target = EL2) : IsaWitness.Std.SimdAccess.el2At entry.regs = true := by
    have enabled :=
      (el2Enabled_congr u entry entryRegs userU.noAArch32Above.2.2).trans (targetEnabled at2)
    have query := el2Enabled_run entry
    rw [enabled] at query
    have canonical := IsaWitness.Std.Mem.el2_run entry.regs
      entryUser.noAArch32Above entryUser.aa64el0 entry rfl
    exact (EStateM.Result.ok.inj (canonical.symm.trans query)).1
  have epilogue := entry_epilogue_ready receipt targetLevels (frame ▸ noRme)
    (frame ▸ have3) (frame ▸ secure) entryUser.noAArch32Above entryUser.aa64el0
    entryEL2 (frame ▸ noStep) (frame ▸ idle)
  refine ⟨final, ?_, epilogue⟩
  rw [route, ht]
  simp only [bind, EStateM.bind, hLog]
  exact finished

/-- Execution controls needed by synchronous exception entry and the instruction-fetch abort route.
    -/
def CycleSynchronousEntryConfig (r : Regs) : Prop :=
  EntryLivenessConfig r ∧ featureAt r .FEAT_TME = false ∧ featureAt r .FEAT_NV2 = false

/-- The four bytes returned by a normal instruction-fetch walk are backed outside model I/O. -/
def FetchPhysicalBacking (s : State) (c : Cfg) : Prop :=
  ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      (∀ i, i < 4 → isMMIO (pa + i) = false) ∧
      ReadBacked 4 pa {s with mem := applyUpdate c.ee s.mem alt.update}

theorem fetchNone_fault_of_physicalBacking {s : State} {c : Cfg} (scope : FetchScope s)
    (config : cfgAt s s.regs._PC = some c)
    (normal : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false)
    (backed : FetchPhysicalBacking s c) (absent : fetchWord? s s.regs._PC = none) :
    ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
  intro alt member
  cases result : alt.outcome with
  | fault kind level => exact ⟨kind, level, rfl⟩
  | ok pa attrs nG gp =>
    have selected := fetchOk_unique_of_normal c (memOf s) s.regs._PC member result
      (normal alt member pa attrs nG gp result)
    obtain ⟨readable, bytes⟩ := backed alt member pa attrs nG gp result
    obtain ⟨word, found⟩ := fetchWord_of_readBacked s s.regs._PC c pa alt.update
      config scope.ready.aligned selected readable bytes
    rw [absent] at found
    cases found

theorem cycleFetch_fault_outcome (s : IsaWitness.Std.State) (c : Cfg) (phase : CycleExecReady s)
    (controls : CycleSynchronousEntryConfig s.regs)
    (scope : FetchScope s) (config : cfgAt s s.regs._PC = some c)
    (normal : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false)
    (backed : FetchPhysicalBacking s c)
    (view : fetchWord? s s.regs._PC = none) :
    ∃ t, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .error
        (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have fault := fetchNone_fault_of_physicalBacking scope config normal backed view
  obtain ⟨entryConfig, noTme, nv2Off⟩ := controls
  have noPfar : featureAt s.regs .FEAT_PFAR = false := entryConfig.2.2.2.2.2.1
  obtain ⟨ad, before, tail, shape, kind, ctx, gp, regs, result⟩ :=
    actualFetchAbortCut s scope c config fault step.user nv2Off
  have halted : haltedAt before.regs = false := by
    rw [regs]
    cases gp <;> exact haltedAt_of_off step.off
  have quiet : CatchQuiet before := by
    have source := catchQuiet_of_off s s step.off (same_refl' s)
    unfold CatchQuiet at *
    rw [regs]
    cases gp <;> exact source
  have noRmeSource : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  have noRme : featureAt before.regs .FEAT_RME = false := by
    rw [regs]
    cases gp <;> exact noRmeSource
  have tme : featureAt before.regs .FEAT_TME = false := by
    rw [regs]
    cases gp <;> exact noTme
  have pfar : featureAt before.regs .FEAT_PFAR = false := by
    rw [regs]
    cases gp <;> exact noPfar
  have entryCfg : EntryLivenessConfig before.regs := by
    rw [regs]
    apply EntryLivenessConfig.congr (a := s.regs)
    · cases gp <;> rfl
    · cases gp <;> rfl
    · cases gp <;> rfl
    · exact entryConfig
  have noStep : _get_MDSCR_EL1_Type_SS (MDSCR_EL1.get before.regs) = 0#1 := by
    rw [regs]
    cases gp <;> exact step.off.mdscr.1
  have idle : SPESampleInFlight.get before.regs = false := by
    rw [regs]
    cases gp <;> exact step.off.speIdle
  have actualSecurity : NonSecureCycle before.regs := by
    rw [regs]
    cases gp <;> exact security
  obtain ⟨after, resultAbort, epilogue⟩ :=
    fetchAbortTaken before s.regs._PC ad.fault ctx halted quiet entryCfg noRme tme pfar
      noStep idle actualSecurity kind shape
  exact ⟨after, by simp only [result, bind, EStateM.bind, resultAbort], epilogue⟩

theorem cycleFetch_noME (s : IsaWitness.Std.State) (c : Cfg) (phase : CycleExecReady s)
    (controls : CycleSynchronousEntryConfig s.regs)
    (scope : FetchScope s) (config : cfgAt s s.regs._PC = some c)
    (normal : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false)
    (backed : FetchPhysicalBacking s c) :
    NoME (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s := by
  cases view : fetchWord? s s.regs._PC with
  | some word =>
    obtain ⟨_, _, _, _, result, _, _, _, _⟩ := fetchProducer s scope word view
    exact noME_of_ok result
  | none =>
    obtain ⟨_, result, _⟩ :=
      cycleFetch_fault_outcome s c phase controls scope config normal backed view
    refine noME_iff.2 fun error endState failed => ?_
    rw [result] at failed
    cases failed
    exact ⟨_, rfl⟩

private theorem undefinedCut (s : IsaWitness.Std.State) (el0 : s.regs.PSTATE.EL = EL0) :
    ∃ (entry : IsaWitness.Std.State) (rec : ExceptionRecord),
      Same s entry ∧ ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        undefinedFaultRoute next () s =
          next (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27))
            rec s.regs._PC 0 entry := by
  let u := (el2Enabled s).2
  have hEL2 : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have ur : u.regs = s.regs := el2Enabled_regs s
  have hPC := thisInstrAddr_run u
  obtain ⟨rec, ⟨t, ht, tr, tm, tt, te⟩, _, _⟩ := excSyndrome_keeps .Exception_Uncategorized u
  have frame := el2Enabled_frame s
  have hBelow : (t.regs.PSTATE.EL.toNat >b EL1.toNat) = false := by rw [tr, ur, el0]; rfl
  have read : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have tread : readReg Register.PSTATE t = .ok t.regs.PSTATE t := rfl
  have hH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← ur]; rfl
  rw [ur] at hPC
  refine ⟨t, rec, ⟨tr.trans ur, tm.trans frame.2.1, tt.trans frame.2.2.2.2.2.2,
                   te.trans frame.2.2.1⟩, ?_⟩
  intro next
  cases is2 : (el2Enabled s).1
  · simp only [undefinedFaultRoute, bind, EStateM.bind, read, el0, beq_self_eq_true, ite_true,
               hEL2, is2,
      Bool.false_eq_true, ite_false, pure_apply, hPC, ht, tread, hBelow, undefTarget_eq,
          Bool.false_and]
    rfl
  · by_cases tge : ((Register.HCR_EL2.get s.regs).getLsbD 27) = true <;>
      simp only [undefinedFaultRoute, bind, EStateM.bind, read, el0, beq_self_eq_true, ite_true,
                 hEL2, is2,
        Bool.false_eq_true, ite_false, pure_apply, hH, hcr_tge_beq, tge, hPC, ht, tread, hBelow,
        undefTarget_eq, Bool.true_and] <;> rfl

/-- The model's Undefined handler reaches the epilogue with the controls
established by the actual EL1 or EL2 exception-entry receipt. -/
theorem cycleUndefined_epilogue_ready (f : Form) (s : IsaWitness.Std.State)
    (phase : CycleExecReady s) (ready : UserReady f s)
        (controls : CycleSynchronousEntryConfig s.regs) :
    CycleEpilogueReady (stateOf (AArch64_UndefinedFault () s)) := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨entry, record, same, routed⟩ := undefinedCut s ready.el0
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have noTme : featureAt s.regs .FEAT_TME = false := controls.2.1
  have ctx := branchTargetEntry_ctx s entry same step.user step.off security.1 noTme
  have quiet := catchQuiet_of_off s entry step.off same
  obtain ⟨t, result⟩ := undefinedFaultRoute_taken f s entry target record s.regs._PC 0
    ready controls.1 routed ctx quiet
  have actual : AArch64_TakeException target record s.regs._PC 0 entry =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rw [← undefinedFaultRoute_agrees, routed] at result
    exact result
  have receipt := ((Iesb.takeException_observed target record s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t actual).2
  have entryPhase : CycleExecReady entry := (cycleExecReady_iff entry).2
    ⟨stepReady_of_same same step, same.1 ▸ security⟩
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target
    rw [undefTarget_eq]
    split <;> simp
  have enables : target = EL2 → ∃ u, EL2Enabled () entry = .ok true u := by
    intro at2
    have enabled := undefTarget_el2 _ _ at2
    have query := el2Enabled_run entry
    rw [el2Enabled_congr s entry same.1 step.user.noAArch32Above.2.2, enabled] at query
    exact ⟨_, query⟩
  simpa only [result, stateOf] using entry_epilogue_of_exec entryPhase receipt levels enables

theorem cycleExecHandler_noME (f : Form) (s : IsaWitness.Std.State) (phase : CycleExecReady s)
    (ready : UserReady f s)
    (controls : CycleSynchronousEntryConfig s.regs) (enc : __InstrEnc) (w : BitVec 32)
        (ex : exception) :
    NoME (execHandler enc w ex) s := by
  obtain ⟨step, _⟩ := (cycleExecReady_iff s).1 phase
  have a64 : UsingAArch32 () s = .ok false s :=
    usingAArch32_false s ready.aarch64 (by simp [ready.aa64el0])
  by_cases trapped : ((IsSEE ex || IsUNDEFINED ex) || IsUNPREDICTABLE ex) = true
  · obtain ⟨entry, rec, same, routed⟩ := undefinedCut s ready.el0
    have noTme : featureAt s.regs .FEAT_TME = false := controls.2.1
    have ctx := branchTargetEntry_ctx s entry same step.user step.off controls.1.2.2.2.2.1 noTme
    have quiet := catchQuiet_of_off s entry step.off same
    obtain ⟨t, result⟩ :=
      undefinedFaultRoute_taken f s entry _ rec _ _ ready controls.1 routed ctx quiet
    have handler : execHandler enc w ex s = AArch64_UndefinedFault () s := by
      simp only [execHandler, trapped, ite_true, bind, EStateM.bind, a64, Bool.false_eq_true,
                 ite_false]
    refine noME_iff.2 fun error endState failed => ?_
    rw [handler, result] at failed
    cases failed
    exact ⟨_, rfl⟩
  · unfold execHandler
    rw [ite_eq_right trapped]
    by_cases taken : IsExceptionTaken ex = true
    · rw [ite_eq_left taken]
      exact noME_of_ok rfl
    · rw [ite_eq_right taken]
      refine noME_iff.2 fun error endState failed => ?_
      change EStateM.Result.error (Sail.Error.User ex) s = .error error endState at failed
      cases failed
      exact ⟨_, rfl⟩

/-- Close the two synchronous obligations used by the cycle under the execution-phase and backed
    fetch conditions. -/
theorem cycleExcEntryNoME {I : IsaWitness.Std.State → Prop}
    (phase : ∀ s, I s → CycleExecReady s)
    (profile : ∀ s, I s → ∃ f, UserReady f s ∧ CycleSynchronousEntryConfig s.regs)
    (fetchMem : ∀ s, I s → FetchScope s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      FetchPhysicalBacking s c) :
    ExcEntryNoME I := by
  apply (excEntryNoME_iff I).2
  constructor
  · intro enc word err s start
    obtain ⟨f, ready, controls⟩ := profile s start
    exact cycleExecHandler_noME f s (phase s start) ready controls enc word err
  · intro s start scope _
    obtain ⟨_, _, controls⟩ := profile s start
    obtain ⟨c, config, normal, backed⟩ := fetchMem s start scope
    exact cycleFetch_noME s c (phase s start) controls scope config normal backed


end IsaWitness.Std.UserView
end
