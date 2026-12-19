/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg5Eq
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Vo
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only

public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbSuffix
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleWalkEventsBase
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.CatchEvents
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.EntryPrefix
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.VectorOffsetEvents
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.SavedPstateEvents
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.ReportEvents
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.SaveEvents
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.BranchEvents
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.SveEvents
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Only
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace EntryEv
source_no_user voBlock_noUser : fun (el : BitVec 2) (off : Int) => voBlock el off
source_no_user spsrBlock_noUser : fun (el : BitVec 2) (rec : ExceptionRecord) => spsrBlock el rec
source_no_user seg4pre_noUser :
  fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int) =>
    seg4pre el rec ret vo
source_no_user head5_noUser :
  fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off vo : Int) (spsr : BitVec 64) =>
    head5 el rec ret off false false vo spsr
source_no_user post5_noUser :
  fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off vo : Int) (spsr : BitVec 64) =>
    post5 el rec ret off false false vo spsr
source_projection_frame voBlock_osec :
  fun (el : BitVec 2) (off : Int) => voBlock el off using osec
source_projection_frame spsrBlock_osec :
  fun (el : BitVec 2) (rec : ExceptionRecord) => spsrBlock el rec using osec
source_projection_frame seg4pre_osec :
  fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int) =>
    seg4pre el rec ret vo using osec
source_projection_frame head5_osec :
  fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off vo : Int) (spsr : BitVec 64) =>
    head5 el rec ret off false false vo spsr using osec
source_projection_frame post5_osec :
  fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off vo : Int) (spsr : BitVec 64) =>
    post5 el rec ret off false false vo spsr using osec
end EntryEv
open EntryEv

theorem seg2_log (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (u t : State)
    (e : exception) (hq : (osec u).extractLsb' 0 32 = 0#32)
    (h : seg2 el rec ret off false false u = .error (.User e) t) :
    t.events = u.events := by
  rw [seg2_vo] at h
  obtain ⟨vo, u3, hvo, h⟩ := bind_user h (voBlock_noUser el off u)
  rw [seg3_spsr] at h
  obtain ⟨spsr, u3', hsp, h⟩ := bind_user h (spsrBlock_noUser el rec u3)
  simp only [bind, EStateM.bind, pure, EStateM.pure, HaveNV2Ext, isFeatureImplemented_run] at h
  obtain ⟨rec', h⟩ : ∃ rec' : ExceptionRecord,
      seg4 el rec' ret off false false vo spsr u3' = .error (.User e) t := ⟨_, h⟩
  rw [seg4_split] at h
  obtain ⟨_, u4, hpre, h⟩ := bind_user h (seg4pre_noUser el rec' ret vo u3')
  rw [seg5_split] at h
  obtain ⟨_, u5, hh5, h⟩ := bind_user h (head5_noUser el rec' ret off vo spsr u4)
  obtain ⟨_, u6, hp5, h⟩ := bind_user h (post5_noUser el rec' ret off vo spsr u5)
  have ho6 : osec u6 = osec u := by
    have a1 := voBlock_osec el off u; rw [hvo] at a1
    have a2 := spsrBlock_osec el rec u3; rw [hsp] at a2
    have a3 := seg4pre_osec el rec' ret vo u3'; rw [hpre] at a3
    have a4 := head5_osec el rec' ret off vo spsr u4; rw [hh5] at a4
    have a5 := post5_osec el rec' ret off vo spsr u5; rw [hp5] at a5
    exact a5.trans (a4.trans (a3.trans (a2.trans a1)))
  have hq6 : (u6.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32 := by
    have : u6.regs.bank_BitVec_64 .OSECCR_EL1 = osec u := ho6
    rw [this]; exact hq
  obtain ⟨hcn, hck⟩ := catch_quiet_log u6 hq6
  simp only [catchEoi] at h
  rcases bind_error h with hk | ⟨_, u7, hc7, heoi⟩
  · exact absurd hk (hcn e t)
  · have ht : t = u7 := by
      simp [EndOfInstruction, PreSail.sailThrow, sailThrow,
        EStateM.throw] at heoi
      exact heoi.2.symm
    subst ht
    have he : t.events = u6.events := congrArg (fun q => q.2.2.2) (hck t hc7)
    rw [he]
    have a1 := voBlock_log el off u; rw [hvo] at a1
    have a2 := spsrBlock_log el rec u3; rw [hsp] at a2
    have a3 := seg4pre_log el rec' ret vo u3'; rw [hpre] at a3
    have a4 := head5_log el rec' ret off vo spsr u4; rw [hh5] at a4
    have a5 := post5_log el rec' ret off vo spsr u5; rw [hp5] at a5
    exact a5.trans (a4.trans (a3.trans (a2.trans a1)))

/-- Entry after the exception marker preserves the event log, including the IESB paths. -/
public theorem takeException_events (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int)
    (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) : t.events = s.events := by
  obtain ⟨s2, u, w, hr, he, hm, hw, ht⟩ :=
    Iesb.takeException_segment_log el rec ret off s t hc hq e h
  have ho := mz_osec el s2
  rw [hm] at ho
  change osec u = osec s2 at ho
  have hqU : CatchQuiet u := by
    change (osec u).extractLsb' 0 32 = 0#32
    rw [ho]
    simpa only [CatchQuiet, osec, hr] using hq
  have hu := mz_log el s2
  rw [hm] at hu
  have tw : t.events = w.events := congrArg (fun q => q.2.2.2) ht
  exact tw.trans
      ((seg2_log el rec ret off u w e hqU hw).trans ((show u.events = s2.events from hu).trans he))
end IsaWitness.Std.Exception
