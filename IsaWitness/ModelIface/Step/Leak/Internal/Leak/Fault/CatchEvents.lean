/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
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
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs

public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg5Eq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Vo
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000


source_no_user catchPre_noUser : catchPre
source_projection_frame catchPre_rmte : catchPre using rmte

/-- With no exception catch configured, the halting tail of the catch check does nothing but draw.
    -/
private theorem catchRest_quiet_log (e : Bool) (ss : SecurityState) (w : Bool) (u : State)
    (hq : (u.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32) :
    ∃ v, catchRest e ss w u = .ok () v ∧ rmte v = rmte u := by
  cases w
  · exact ⟨u, rfl, rfl⟩
  · obtain ⟨b, hb⟩ := undef_pure Undef.bool trivial (nextLabel 704 u) (bumpState 704 u)
    simp only [Undef.run] at hb
    have hE : Sail.BitVec.updateSubrange (u.regs.bank_BitVec_32 ._EDECCR) 31 0
        (Sail.BitVec.slice (u.regs.bank_BitVec_64 .OSECCR_EL1) 0 32) = 0#32 := by
      simp only [Sail.BitVec.slice, upd_full32, hq]
    have hbr : (bumpState 704 u).regs = u.regs := rfl
    refine ⟨bumpState 704 u, ?_, rfl⟩
    rcases hf : featureAt u.regs .FEAT_Debugv8p2 <;>
    simp [catchRest, bind, EStateM.bind, occLabel_run, hb, isFeatureImplemented_run,
          HaveExtendedECDebugEvents,
      EDECCR_read, readReg, PreSail.readReg, pure, EStateM.pure, get, getThe, MonadStateOf.get,
          EStateM.get,
      hf, hE, hbr, Sail.BitVec.access]
    all_goals (repeat rw [zb32])
    all_goals (rw [ite_eq_right (by revert e; decide)]; rfl)

/-- **Catch check under CatchQuiet.** With `OSECCR_EL1[31:0] = 0` at the state where the check runs,
    the catch check
raises no architectural exception, and on success keeps registers, memory and tags. -/
theorem catch_quiet_log (u : State)
    (hq : (u.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32) :
    (∀ e t, CheckExceptionCatch true u ≠ .error (.User e) t) ∧
      ∀ t, CheckExceptionCatch true u = .ok () t → rmte t = rmte u := by
  rw [catch_split]
  simp only [bind, EStateM.bind]
  rcases hp : catchPre u with ⟨p, u1⟩ | ⟨err, u1⟩
  · have hr : rmte u1 = rmte u := by
      have := catchPre_rmte u
      rw [hp] at this
      exact this
    have hq1 : (u1.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32 := by
      have : u1.regs = u.regs := congrArg Prod.fst hr
      rw [this]; exact hq
    obtain ⟨v, hv, hvr⟩ := catchRest_quiet_log true p.1 p.2 u1 hq1
    show (∀ e t, catchRest true p.1 p.2 u1 ≠ .error (.User e) t) ∧ ∀ t, catchRest true p.1 p.2 u1 =
        .ok () t → rmte t = rmte u
    rw [hv]
    refine ⟨fun e t h => (nomatch h), fun t h => ?_⟩
    cases h
    exact hvr.trans hr
  · show (∀ e t, EStateM.Result.error err u1 ≠ (.error (.User e) t : EStateM.Result _ State Unit)) ∧
      ∀ t, (EStateM.Result.error err u1 : EStateM.Result _ State Unit) = .ok () t → rmte t = rmte u
    refine ⟨fun e t h => ?_, fun t h => (nomatch h)⟩
    cases h
    exact catchPre_noUser u e u1 hp

end IsaWitness.Std.Exception
end
