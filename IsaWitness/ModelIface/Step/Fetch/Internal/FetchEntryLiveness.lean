/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Entry.Internal.SynchronousEntry
import IsaWitness.ModelIface.Step.Entry.Internal.SynchronousEntry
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.EntryAbortRoute
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.EntryAbortRoute.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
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
public import IsaWitness.ModelIface.Core.Tools.Quiet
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
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The routed stage-1 instruction-fetch abort reaches its architectural exception outcome. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open ArmFull.Register

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def StepInt.fetchAbortRoute (onEntry : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit)
    (vaddress : (BitVec 64)) (fault : FaultRecord) : SailM Unit :=
  do
  let w__0 ← (( do (IsDebugException fault) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((BEq.beq fault.access.acctype AccessType.AccessType_IFETCH) : Bool)
      then
        (do
          let w__2 ← (( do
            (pure ((← do
                  (UsingAArch32 ())) && ((fault.debugmoe == DebugException_VectorCatch) : Bool))) )
            : SailM Bool )
          if (w__2 : Bool)
          then
            (do
              (AArch64_VectorCatchException fault))
          else
            (do
              (AArch64_BreakpointException fault)))
      else
        (do
          (AArch64_WatchpointException vaddress fault)))
  else
    (do
      let w__4 ← (( do
        if (((bne fault.gpcf.gpf GPCF.GPCF_None) : Bool) : Bool)
        then
          (do
            (ReportAsGPCException fault))
        else (pure false) ) : SailM Bool )
      if (w__4 : Bool)
      then
        (do
          (TakeGPCException vaddress fault))
      else
        (do
          if ((BEq.beq fault.access.acctype AccessType.AccessType_IFETCH) : Bool)
          then
            (do
              (instructionAbortRoute onEntry vaddress fault))
          else
            (do
              (AArch64_DataAbort vaddress fault))))

theorem fetchAbortRoute_agrees : StepInt.fetchAbortRoute AArch64_TakeException = AArch64_Abort := by
  unfold StepInt.fetchAbortRoute AArch64_Abort
  rw [instructionAbortRoute_agrees]

private theorem fetchChecked (va : BitVec 64) (fault : FaultRecord) (s : State)
    (user : Debug.UserCtx s) (hp : featureAt s.regs .FEAT_PFAR = false)
    (fetch : fault.access.acctype = .AccessType_IFETCH) (shape : TranslationFaultShape fault) :
    ∃ out,
      StepInt.fetchAbortRoute (checkCut (CutFacts s .Exception_InstructionAbort))
        va fault s = .ok ()
        out :=
      by
  let next := checkCut (CutFacts s .Exception_InstructionAbort)
  obtain ⟨u, hDebug, uRegs, _, _, _⟩ := rq_isDebugException s fault shape s ⟨rfl, rfl, rfl, rfl⟩
  have hKind : (fault.access.acctype == .AccessType_IFETCH) = true := by rw [fetch]; rfl
  have hGpc : (fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [shape.noGpc]; rfl
  have route : StepInt.fetchAbortRoute next va fault s = instructionAbortRoute next va fault u := by
    simp only [StepInt.fetchAbortRoute, bind, EStateM.bind, hDebug, Bool.false_eq_true,
      ite_false, ite_true,
      hGpc, pure_apply, hKind]
  rw [route]
  have userU := userCtx_congr user uRegs
  have noAsync : fault.statuscode ≠ .Fault_AsyncExternal := by
    rcases shape.code with h | h | h | h | h <;> rw [h] <;> intro he <;> cases he
  obtain ⟨Y, t, ⟨rec, b, bs, kept, y⟩, ts, ht⟩ :=
    instructionAbortRoute_lead next va fault u _ false _ _ shape.noGpc (Or.inl userU.el0)
      noAsync (rq_isExternalAbort u fault shape) (rq_dfault u) (rq_rme u)
      (rq_el2Enabled u userU.noAArch32Above.2.2) (rq_isSecondStage u fault shape)
      (fun t same => keeps_absyn _ _ _ _ t (userCtx_congr userU same.1) shape)
  obtain ⟨s', hSyn, _, _, _, _⟩ := kept
  have bRegs : b.regs = s.regs := bs.1.trans uRegs
  have bPfar : featureAt b.regs .FEAT_PFAR = false := by rwa [bRegs]
  obtain ⟨rKind, rPa⟩ := instructionAbortSyndrome_fields _ _ _ b s' rec shape bPfar hSyn
  obtain ⟨final, hLog, logRegs⟩ : ∃ out, take_exception (some fault) t = .ok () out ∧
      out.regs = t.regs := ⟨_, rfl, rfl⟩
  have checked : CutFacts s .Exception_InstructionAbort rec final :=
    ⟨congrArg noSS (logRegs.trans (ts.1.trans uRegs)), rKind, rPa⟩
  refine ⟨final, ?_⟩
  rw [ht, y]
  simp only [bind, EStateM.bind, hLog, show ∀ el ret off,
             next el rec ret off final = .ok () final from
    fun el ret off => checkCut_of_facts checked el ret off]


theorem fetchAbortRoute_taken (f : Form) (va : BitVec 64) (fault : FaultRecord) (s entry : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (configuration : EntryLivenessConfig s.regs)
    (fetch : fault.access.acctype = .AccessType_IFETCH) (shape : TranslationFaultShape fault)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      StepInt.fetchAbortRoute next va fault s = next el rec ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) t := by
  have noPfar : featureAt s.regs .FEAT_PFAR = false := configuration.2.2.2.2.2.1
  have facts := checkedCut (fun k => StepInt.fetchAbortRoute k va fault)
    s entry el rec ret off routed _
    (fetchChecked va fault s (Debug.UserCtx.of_ready ready) noPfar fetch shape)
  obtain ⟨t, ht⟩ := take_at_known_cut f s entry .Exception_InstructionAbort el rec ret off
    ready configuration ctx quiet facts
        ((entryLivenessKind_iff _).mpr (.inl (.inr (.inr (.inl rfl))))) (by
      intro h
      simp [entryReportReadsLength_iff] at h)
  exact ⟨t, by rw [← fetchAbortRoute_agrees, routed, ht]⟩

end IsaWitness.Std.UserView

