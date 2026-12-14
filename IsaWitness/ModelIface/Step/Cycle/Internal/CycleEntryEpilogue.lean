/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Post5Split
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Post5Split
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! The observed exception-entry footprint leaves the control registers used by the
epilogue unchanged. The entry receipt supplies the actual target exception level. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Mem IsaWitness.Std.Regime
    IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception
open IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace IsaWitness.Std.UserView

private def savedControls (r : Regs) :=
  (r.FeatureImpl, Register.SCR_EL3.get r, Register.MDSCR_EL1.get r,
  Register.SPESampleInFlight.get r)

private def changesControls (loc : Loc) : Bool :=
  decide (loc = .field .FeatureImpl ∨ loc = .bBitVec_64 .SCR_EL3 ∨
    loc = .bBitVec_64 .MDSCR_EL1 ∨ loc = .bBool .SPESampleInFlight)

private theorem copy_controls (loc : Loc) (s t : Regs) (kept : changesControls loc = false) :
    savedControls (loc.copy s t) = savedControls t := by
  have avoid : ¬ (loc = .field .FeatureImpl ∨ loc = .bBitVec_64 .SCR_EL3 ∨
      loc = .bBitVec_64 .MDSCR_EL1 ∨ loc = .bBool .SPESampleInFlight) :=
    of_decide_eq_false kept
  cases loc with
  | field name =>
    cases name <;> first | rfl | exact (avoid (.inl rfl)).elim
  | bBitVec_64 k =>
    have scr : k ≠ .SCR_EL3 := fun eq => avoid (.inr (.inl (congrArg _ eq)))
    have md : k ≠ .MDSCR_EL1 := fun eq => avoid (.inr (.inr (.inl (congrArg _ eq))))
    simp [savedControls, Loc.copy, Register.SCR_EL3, Register.MDSCR_EL1, Regs.ref_BitVec_64,
      RegMap.set, scr, md, Ne.symm scr, Ne.symm md]
  | bBool k =>
    have idle : k ≠ .SPESampleInFlight := fun eq => avoid (.inr (.inr (.inr (congrArg _ eq))))
    simp [savedControls, Loc.copy, Register.SPESampleInFlight, Regs.ref_Bool,
      RegMap.set, idle, Ne.symm idle]
  | _ => rfl

private theorem restore_controls (fp : Footprint) (s t : Regs)
    (disjoint : ∀ loc ∈ fp, changesControls loc = false) :
    savedControls (fp.restore s t) = savedControls t := by
  induction fp generalizing t with
  | nil => rfl
  | cons loc rest ih =>
    rw [Exception.restore_cons, ih _ (fun k hk => disjoint k (List.mem_cons_of_mem _ hk)),
      copy_controls _ _ _ (disjoint _ List.mem_cons_self)]

private theorem modelControls_restore {el : BitVec 2} (target : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (r t : Regs) :
    savedControls
        ((entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).restore
         r t) =
      savedControls t := by
  apply restore_controls
  intro loc member
  have all : ((entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
      fun l => !changesControls l) = true := by
    rcases target with rfl | rfl | rfl <;> decide
  have valid := List.all_eq_true.mp all loc member
  cases h : changesControls loc <;> simp_all

private theorem pstateEL (q : EntryQ) (el : BitVec 2) (p : ProcState) :
    (entryPState q el p).EL = el := by
  simp only [entryPState, apply_ite ProcState.EL, ite_self]
  repeat' split <;> rfl

/-- An observed EL1, EL2 or EL3 entry receipt supplies readiness for the cycle epilogue. -/
theorem entry_epilogue_ready_at {s t : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int}
    (receipt : Iesb.Receipt Iesb.entrySub el rec ret off s t)
    (target : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (has3 : haveEL s.regs EL3 = true)
    (ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (el2 : el = EL2 → el2At s.regs = true)
    (noStep : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (idle : Register.SPESampleInFlight.get s.regs = false) :
    CycleEpilogueReady t := by
  obtain ⟨q,d,_,_,_,ps,_,_,fp,_,_⟩ := receipt
  have saved := modelControls_restore target s.regs t.regs
  rw [fp] at saved
  have feats : t.regs.FeatureImpl = s.regs.FeatureImpl := (congrArg Prod.fst saved).symm
  have scr : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs :=
    (congrArg (fun p => p.2.1) saved).symm
  have mdscr : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs :=
    (congrArg (fun p => p.2.2.1) saved).symm
  have now : t.regs.PSTATE.EL = el := by rw [ps]; exact pstateEL q el s.regs.PSTATE
  have feat (f : Feature) : featureAt t.regs f = featureAt s.regs f := by unfold featureAt; rw
      [feats]
  have at2 : el2At t.regs = el2At s.regs := by
    simp only [el2At, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, feat, scr]
  refine (cycleEpilogueReady_iff t).2 ⟨(congrArg (fun p => p.2.2.2) saved).symm.trans idle,
    fun _ => (cycleEndRouting_iff t).2 ?_⟩
  refine ⟨(feat _).trans noRme, ?_, ?_, ?_, (feat _).trans h64, ?_, ?_⟩
  · simpa only [haveEL, feat] using has3
  · exact (congrArg _ scr).trans ns
  · exact ⟨(feat _).trans h32.1, (feat _).trans h32.2.1, (feat _).trans h32.2.2⟩
  · rw [now, at2]
    exact el2
  · exact (congrArg _ mdscr).trans noStep


theorem entry_epilogue_ready {s t : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int}
    (receipt : Iesb.Receipt Iesb.entrySub el rec ret off s t)
    (target : el = EL1 ∨ el = EL2)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (has3 : haveEL s.regs EL3 = true)
    (ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (el2 : el = EL2 → el2At s.regs = true)
    (noStep : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (idle : Register.SPESampleInFlight.get s.regs = false) : CycleEpilogueReady t :=
  entry_epilogue_ready_at receipt (target.imp id Or.inl) noRme has3 ns h32 h64 el2 noStep idle

end IsaWitness.Std.UserView
end
