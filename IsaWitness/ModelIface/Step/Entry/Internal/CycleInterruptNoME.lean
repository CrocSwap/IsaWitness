/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Entry.Internal.InterruptEntryLiveness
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
public import IsaWitness.ModelIface.Step.Entry.Internal.CycleEntryNoME

public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs

public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! The actual A64 pending poll and the architectural routes it can select. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Exception

private abbrev State := IsaWitness.Std.State

/-- The facts about the destination needed by the entry context. -/
private def InterruptTarget (s : State) (el : BitVec 2) : Prop :=
  el ≠ EL0 ∧ haveEL s.regs el = true ∧ (el = EL2 → (el2Enabled s).1 = true)

private theorem physicalTarget (s : State) (route3 route2 : Bool)
    (h3 : route3 = true → haveEL s.regs EL3 = true)
    (h2 : route2 = true → (el2Enabled s).1 = true) :
    InterruptTarget s (if route3 then EL3 else if route2 then EL2 else EL1) := by
  cases is3 : route3
  · cases is2 : route2
    · exact ⟨by decide, rfl, fun h => by cases h⟩
    · have e2 := h2 is2
      exact ⟨by decide, el2Enabled_haveEL s e2, fun _ => e2⟩
  · exact ⟨(by intro equal; cases equal), h3 is3, (fun equal => by cases equal)⟩

private theorem el2Frame (s : State) : Same s (el2Enabled s).2 := by
  have h := el2Enabled_frame s
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.2, h.2.2.1⟩

private theorem physicalIRQCut (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32el3 : featureAt s.regs .FEAT_AA32EL3 = false) :
    ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
      Same s entry ∧ InterruptTarget entry el ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        physicalIRQRoute next () s = next el rec s.regs._PC 0x80 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, _, _⟩ := excSyndrome_keeps .Exception_IRQ u
  have se : Same s entry := same_trans' us ⟨er, em, et, ee⟩
  let to3 := haveEL s.regs EL3 && (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) == 1#1)
  let to2 := (el2Enabled s).1 && ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) ||
    (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1))
  let target := if to3 then EL3 else if to2 then EL2 else EL1
  have route : InterruptTarget s target :=
    physicalTarget s to3 to2 (fun h => (Bool.and_eq_true_iff.mp h).1)
        (fun h => (Bool.and_eq_true_iff.mp h).1)
  have dest : InterruptTarget entry target := by
    unfold InterruptTarget at *
    exact ⟨route.1, by rw [se.1]; exact route.2.1, fun is2 => by
      have eq := el2Enabled_congr entry s se.1.symm (by rwa [se.1])
      exact eq.symm.trans (route.2.2 is2)⟩
  refine ⟨entry, target, rec, se, dest, ?_⟩
  intro next
  have query3 : HaveEL EL3 s = .ok (haveEL s.regs EL3) s := haveEL_run EL3 s
  have rP : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have rE : readReg Register.PSTATE entry = .ok s.regs.PSTATE entry := by rw [← se.1]; rfl
  have rS : readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s := rfl
  have rH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have eq2 : (EL0 == EL2) = false := rfl
  have ne3 : (EL0 != EL3) = true := rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) entry = .ok () entry := rfl
  unfold target to3 to2
  cases is3 : haveEL s.regs EL3 <;> cases is2 : (el2Enabled s).1 <;>
    by_cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route2 : (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route3 : (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) == 1#1) = true <;>
    simp only [physicalIRQRoute, bind, EStateM.bind, query3, is3, is2, en, tge, route2, route3,
               rP, rE, rS, rH,
      pc, hRec, el0, eq2, ne3, beq_self_eq_true, ite_true, ite_false, pure_apply,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.or_true,
          Bool.or_false,
      assertOk] <;> rfl

private theorem physicalFIQCut (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32el3 : featureAt s.regs .FEAT_AA32EL3 = false) :
    ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
      Same s entry ∧ InterruptTarget entry el ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        physicalFIQRoute next () s = next el rec s.regs._PC 0x100 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, _, _⟩ := excSyndrome_keeps .Exception_FIQ u
  have se : Same s entry := same_trans' us ⟨er, em, et, ee⟩
  let to3 := haveEL s.regs EL3 && (_get_SCR_EL3_Type_FIQ (Register.SCR_EL3.get s.regs) == 1#1)
  let to2 := (el2Enabled s).1 && ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) ||
    (_get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) == 1#1))
  let target := if to3 then EL3 else if to2 then EL2 else EL1
  have route : InterruptTarget s target :=
    physicalTarget s to3 to2 (fun h => (Bool.and_eq_true_iff.mp h).1)
        (fun h => (Bool.and_eq_true_iff.mp h).1)
  have dest : InterruptTarget entry target := by
    unfold InterruptTarget at *
    exact ⟨route.1, by rw [se.1]; exact route.2.1, fun is2 => by
      have eq := el2Enabled_congr entry s se.1.symm (by rwa [se.1])
      exact eq.symm.trans (route.2.2 is2)⟩
  refine ⟨entry, target, rec, se, dest, ?_⟩
  intro next
  have query3 : HaveEL EL3 s = .ok (haveEL s.regs EL3) s := haveEL_run EL3 s
  have rP : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have rE : readReg Register.PSTATE entry = .ok s.regs.PSTATE entry := by rw [← se.1]; rfl
  have rS : readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s := rfl
  have rH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have eq2 : (EL0 == EL2) = false := rfl
  have ne3 : (EL0 != EL3) = true := rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) entry = .ok () entry := rfl
  unfold target to3 to2
  cases is3 : haveEL s.regs EL3 <;> cases is2 : (el2Enabled s).1 <;>
    by_cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route2 : (_get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route3 : (_get_SCR_EL3_Type_FIQ (Register.SCR_EL3.get s.regs) == 1#1) = true <;>
    simp only [physicalFIQRoute, bind, EStateM.bind, query3, is3, is2, en, tge, route2, route3,
               rP, rE, rS, rH,
      pc, hRec, el0, eq2, ne3, beq_self_eq_true, ite_true, ite_false, pure_apply,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.or_true,
          Bool.or_false,
      assertOk] <;> rfl

private theorem virtualIRQCut (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (enabled : (el2Enabled s).1 = true)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1)
    (routed : _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 1#1) :
    ∃ (entry : State) (rec : ExceptionRecord), Same s entry ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        virtualIRQRoute next () s = next EL1 rec s.regs._PC 0x80 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok true u := by rw [el2Enabled_run, enabled]
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, _, _⟩ := excSyndrome_keeps .Exception_IRQ u
  refine ⟨entry, rec, ⟨er.trans us.1, em.trans us.2.1, et.trans us.2.2.1, ee.trans us.2.2.2⟩, ?_⟩
  intro next
  have rP : readReg PSTATE s = .ok s.regs.PSTATE s := rfl
  have rH : readReg HCR_EL2 u = .ok (HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) u = .ok () u := rfl
  simp only [virtualIRQRoute, bind, EStateM.bind, rP, el0, beq_self_eq_true, ite_true, en,
    assertOk, rH, tge, routed, pc, hRec, pure_apply]
  rfl

private theorem virtualFIQCut (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (enabled : (el2Enabled s).1 = true)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1)
    (routed : _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 1#1) :
    ∃ (entry : State) (rec : ExceptionRecord), Same s entry ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        virtualFIQRoute next () s = next EL1 rec s.regs._PC 0x100 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok true u := by rw [el2Enabled_run, enabled]
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, _, _⟩ := excSyndrome_keeps .Exception_FIQ u
  refine ⟨entry, rec, ⟨er.trans us.1, em.trans us.2.1, et.trans us.2.2.1, ee.trans us.2.2.2⟩, ?_⟩
  intro next
  have rP : readReg PSTATE s = .ok s.regs.PSTATE s := rfl
  have rH : readReg HCR_EL2 u = .ok (HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) u = .ok () u := rfl
  simp only [virtualFIQRoute, bind, EStateM.bind, rP, el0, beq_self_eq_true, ite_true, en,
    assertOk, rH, tge, routed, pc, hRec, pure_apply]
  rfl

private def afterVirtualSError (s : State) : Regs :=
  Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs

private theorem virtualSErrorCut (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (ras : featureAt s.regs .FEAT_RAS = true)
    (enabled : (el2Enabled s).1 = true)
    (tge : _get_HCR_EL2_Type_TGE (HCR_EL2.get s.regs) = 0#1)
    (routed : _get_HCR_EL2_Type_AMO (HCR_EL2.get s.regs) = 1#1) :
    ∃ (entry : State) (rec : ExceptionRecord), entry.regs = afterVirtualSError s ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        virtualSErrorRoute next () s = next EL1 rec s.regs._PC 0x180 entry := by
  obtain ⟨_, drawn, hDraw, ds, _, _, _⟩ := keeps_occ_draw 2420
    (fun l => (undefined_bool_at l () : SailM Bool)) (fun _ t => ⟨_, rfl⟩) s
  simp only [bind, EStateM.bind] at hDraw
  let u := (el2Enabled drawn).2
  have en : EL2Enabled () drawn = .ok true u := by
    rw [el2Enabled_run, el2Enabled_congr s drawn ds no32.2.2, enabled]
  have us : u.regs = s.regs := (el2Enabled_regs drawn).trans ds
  have pc := thisInstrAddr_run u
  rw [us] at pc
  obtain ⟨rec, ⟨made, hRec, mr, _, _, _⟩, _, _⟩ := excSyndrome_keeps .Exception_SError u
  have ms := mr.trans us
  have queryRas : HaveRASExt () made = .ok true made := by
    unfold HaveRASExt
    exact (show featureAt made.regs .FEAT_RAS = true by rwa [ms]) ▸ isFeatureImplemented_query
        .FEAT_RAS made
  let vse := VSESR_EL2.get s.regs
  let rec' := { rec with syndrome := (Sail.BitVec.updateSubrange
    (BitVec.update rec.syndrome 24 (Bit (_get_VSESR_EL2_Type_IDS vse))) 23 0
        (_get_VSESR_EL2_Type_ISS vse)) }
  have rV : readReg VSESR_EL2 made = .ok vse made := by rw
      [show vse = VSESR_EL2.get made.regs by rw [ms]]; rfl
  let atClear := (elUsing EL2 made).2
  have hEl : ELUsingAArch32 EL2 made = .ok false atClear := by
    rw [elUsing_run _ _ (by decide), elUsing_false _ _ (ms ▸ no32) (by decide)]
  have cs : atClear.regs = s.regs := (elUsing_regs EL2 made).trans ms
  let entry : State := { atClear with regs := afterVirtualSError s }
  have rC : readReg HCR_EL2 atClear = .ok (HCR_EL2.get s.regs) atClear := by rw [← cs]; rfl
  have write : writeReg HCR_EL2 (Sail.BitVec.updateSubrange (HCR_EL2.get s.regs) 8 8 0#1) atClear =
      .ok () entry := by unfold entry afterVirtualSError; rw [← cs]; rfl
  have cleared : ClearPendingVirtualSError () made = .ok () entry := by
    simp only [ClearPendingVirtualSError, bind, EStateM.bind, hEl, Bool.false_eq_true, ite_false,
               rC, write]
  refine ⟨entry, rec', rfl, ?_⟩
  intro next
  have rP : readReg PSTATE drawn = .ok s.regs.PSTATE drawn := by rw [← ds]; rfl
  have rH : readReg HCR_EL2 u = .ok (HCR_EL2.get s.regs) u := by rw [← us]; rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) u = .ok () u := rfl
  simp only [virtualSErrorRoute, bind, EStateM.bind, hDraw, rP, el0, beq_self_eq_true, ite_true, en,
    assertOk, rH, tge, routed, pc, hRec, queryRas, rV, pure_apply, cleared]
  rfl

private theorem virtualBits (se irq fiq amo imo fmo : BitVec 1) (mask : BitVec 3) :
    let pending := (se +++ (irq +++ fiq)) &&& (amo +++ (imo +++ fmo))
    let unmasked := pending &&& (Complement.complement mask)
    ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access unmasked 2]) == 1#1) = true → amo = 1#1) ∧
    ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access unmasked 1]) == 1#1) = true → imo = 1#1) ∧
    ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access unmasked 0]) == 1#1) = true → fmo = 1#1) := by
  revert se irq fiq amo imo fmo mask
  decide +kernel

private theorem virtualSurveyGuards (s : State) (mask : BitVec 3)
    (el0 : s.regs.PSTATE.EL = EL0) (no32el3 : featureAt s.regs .FEAT_AA32EL3 = false)
    (noNmi : featureAt s.regs .FEAT_NMI = false) :
    ∃ v t, AArch64_PendingUnmaskedVirtualInterrupts mask s = .ok v t ∧ Same s t ∧
      ((v.1 = true → (el2Enabled s).1 = true ∧ _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 1#1) ∧
       (v.2.1 = true → (el2Enabled s).1 = true ∧ _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 1#1) ∧
       (v.2.2 = true → (el2Enabled s).1 = true ∧ _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 1#1)) := by
  obtain ⟨_, wa, first, ar, am, aTags, ae⟩ := keeps_occ_draw 2868
    (fun l => (undefined_bitvector_at l 1 : SailM (BitVec 1))) (fun _ t => ⟨_, rfl⟩) s
  obtain ⟨_, wb, second, br, bm, bt, be⟩ := keeps_occ_draw 2869
    (fun l => (undefined_bitvector_at l 3 : SailM (BitVec 3))) (fun _ t => ⟨_, rfl⟩) wa
  simp only [bind, EStateM.bind] at first second
  have frame : Same s wb := ⟨br.trans ar, bm.trans am, bt.trans aTags, be.trans ae⟩
  let u := (el2Enabled wb).2
  have pre : EL2Enabled () wb = .ok (el2Enabled wb).1 u := el2Enabled_run wb
  have ur : u.regs = s.regs := (el2Enabled_regs wb).trans frame.1
  have proofFrame := IsaWitness.Std.Translate.Proof.el2Enabled_frame wb
  have same : Same s u :=
    ⟨ur, proofFrame.2.1.trans frame.2.1, proofFrame.2.2.2.2.2.2.trans frame.2.2.1,
      proofFrame.2.2.1.trans frame.2.2.2⟩
  have rwP : readReg Register.PSTATE wb = .ok s.regs.PSTATE wb := by rw [← frame.1] <;> rfl
  have rwH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← ur] <;>
      rfl
  have query : HaveFeatNMI () u = .ok false u := by
    unfold HaveFeatNMI
    exact (show featureAt u.regs .FEAT_NMI = false by rwa [ur]) ▸ isFeatureImplemented_query
        .FEAT_NMI u
  have enabled := el2Enabled_congr s wb frame.1 no32el3
  have zeros (m : BitVec 3) :
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 2]) == 1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 1]) == 1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 0]) == 1#1) = (false, false,
          false) := by
    revert m
    decide +kernel
  cases w : (el2Enabled wb).1
  · refine ⟨(false, false, false), u, ?_, same, ?_⟩
    · simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
        rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply]
      exact congrArg (fun v => EStateM.Result.ok v u) (zeros mask)
    · simp
  · by_cases tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1
    · let hcr := Register.HCR_EL2.get s.regs
      let bits := ((_get_HCR_EL2_Type_VSE hcr +++
        (_get_HCR_EL2_Type_VI hcr +++ _get_HCR_EL2_Type_VF hcr)) &&&
        (_get_HCR_EL2_Type_AMO hcr +++ (_get_HCR_EL2_Type_IMO hcr +++ _get_HCR_EL2_Type_FMO hcr)))
        &&&
        (Complement.complement mask)
      let v := (BitVec.setWidth 1 (BitVec.join1 [BitVec.access bits 2]) == 1#1,
        BitVec.setWidth 1 (BitVec.join1 [BitVec.access bits 1]) == 1#1,
        BitVec.setWidth 1 (BitVec.join1 [BitVec.access bits 0]) == 1#1)
      refine ⟨v, u, ?_, same, ?_⟩
      · simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
          rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply,
              rwH, tge, query]
        rfl
      · obtain ⟨a, i, f⟩ := virtualBits (_get_HCR_EL2_Type_VSE hcr) (_get_HCR_EL2_Type_VI hcr)
          (_get_HCR_EL2_Type_VF hcr) (_get_HCR_EL2_Type_AMO hcr) (_get_HCR_EL2_Type_IMO hcr)
          (_get_HCR_EL2_Type_FMO hcr) mask
        exact ⟨fun h => ⟨enabled.symm.trans w, tge, a h⟩,
          fun h => ⟨enabled.symm.trans w, tge, i h⟩,
          fun h => ⟨enabled.symm.trans w, tge, f h⟩⟩
    · refine ⟨(false, false, false), u, ?_, same, ?_⟩
      · have off := beq_eq_false_iff_ne.mpr tge
        simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
          rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply,
              rwH, off]
        exact congrArg (fun v => EStateM.Result.ok v u) (zeros mask)
      · simp
private def FirstZero {α : Type} (m : SailM (Bool × α)) : Prop :=
  ∀ state value final, m state = .ok value final → value.1 = false

private theorem firstZero_bind {α β : Type} (m : SailM α) (tail : α → SailM (Bool × β))
    (safe : ∀ value, FirstZero (tail value)) : FirstZero (m >>= tail) := by
  intro state value final result
  cases step : m state with
  | ok a next =>
    simp only [bind, EStateM.bind, step] at result
    exact safe a next value final result
  | error e next =>
    simp only [bind, EStateM.bind, step] at result
    cases result

private theorem firstZero_pure {α : Type} (value : Bool × α) (first : value.1 = false) :
    FirstZero (pure value) := by
  intro state out final result
  change EStateM.Result.ok value state = .ok out final at result
  cases result
  exact first

private theorem physicalBit (irq fiq : BitVec 1) (mask : BitVec 3) :
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (((0#1 +++ irq) +++ fiq) &&& ~~~mask) 2]) ==
     1#1) = false :=
      by
  revert irq fiq mask
  decide +kernel

/-- The frozen physical survey reports no pending physical SError. -/
private theorem physicalSurveyNoSError (mask : BitVec 3) :
    FirstZero (AArch64_PendingUnmaskedPhysicalInterrupts mask) := by
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  repeat (refine firstZero_bind _ _ fun _ => ?_)
  exact firstZero_pure _ (physicalBit _ _ _)

private def VirtualGuard (s : State) (route : BitVec 64 → BitVec 1) : Prop :=
  (el2Enabled s).1 = true ∧ _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1 ∧
    route (Register.HCR_EL2.get s.regs) = 1#1

private inductive PendingArm (s : State) : SailM Bool → Prop where
  | quiet : PendingArm s (pure false)
  | physicalIrq : PendingArm s (AArch64_TakePhysicalIRQException () >>= fun _ => pure true)
  | physicalFiq : PendingArm s (AArch64_TakePhysicalFIQException () >>= fun _ => pure true)
  | virtualIrq : VirtualGuard s _get_HCR_EL2_Type_IMO →
      PendingArm s (AArch64_TakeVirtualIRQException () >>= fun _ => pure true)
  | virtualFiq : VirtualGuard s _get_HCR_EL2_Type_FMO →
      PendingArm s (AArch64_TakeVirtualFIQException () >>= fun _ => pure true)
  | virtualSError : VirtualGuard s _get_HCR_EL2_Type_AMO →
      PendingArm s (AArch64_TakeVirtualSErrorException () >>= fun _ => pure true)

private theorem leadFrom_bindGuard {α β : Type} {s t : State} {x : SailM α} {f : α → SailM β}
    {P : SailM β → Prop} {G : α → Prop}
    (hx : Same s t → ∃ v, Keeps x t v ∧ G v)
    (hf : ∀ v t', G v → LeadFrom s (f v) t' P) : LeadFrom s (x >>= f) t P := by
  intro e
  obtain ⟨v, ⟨u, hr, a, b, c, d⟩, guard⟩ := hx e
  obtain ⟨Y, endState, supported, frame, result⟩ := hf v u guard (same_trans' e ⟨a, b, c, d⟩)
  exact ⟨Y, endState, supported, frame, by simpa only [bind, EStateM.bind, hr] using result⟩

private theorem filter_true (req pending : Bool)
    (enabled : (if (!req) = true then false else pending) = true) : pending = true := by
  cases req <;> cases pending <;> simp_all

/-- Preserve the routing guard for whichever virtual entry the poll selects. -/
private theorem guardedInterruptHook (s : State) (req : InterruptReq)
    (user : Debug.UserCtx s) (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false) :
    ∃ (selected : SailM Bool) (before : State),
      PendingArm s selected ∧ Same s before ∧ TakePendingInterrupts req s = selected before := by
  have a64 : ∀ t, Same s t → Keeps (UsingAArch32 ()) t false := by
    intro t same
    have query := usingAArch32_false t (same.1 ▸ user.aarch64)
      (by rw [same.1, user.aa64el0]; rfl)
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have tme : ∀ t, Same s t → Keeps (HaveTME ()) t false := by
    intro t same
    have query := isFeatureImplemented_query .FEAT_TME t
    rw [show featureAt t.regs .FEAT_TME = false from same.1 ▸ noTme] at query
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have virtual : ∀ t mask, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedVirtualInterrupts mask) t v
      ∧
      ((v.1 = true → VirtualGuard s _get_HCR_EL2_Type_AMO) ∧
       (v.2.1 = true → VirtualGuard s _get_HCR_EL2_Type_IMO) ∧
       (v.2.2 = true → VirtualGuard s _get_HCR_EL2_Type_FMO)) := by
    intro t mask same
    obtain ⟨v, out, result, frame, se, irq, fiq⟩ :=
      virtualSurveyGuards t mask (same.1 ▸ user.el0) (same.1 ▸ user.noAArch32Above.2.2)
          (same.1 ▸ noNmi)
    have el2 := el2Enabled_congr s t same.1 user.noAArch32Above.2.2
    exact ⟨v, ⟨out, result, frame.1, frame.2.1, frame.2.2.1, frame.2.2.2⟩,
      fun h => by unfold VirtualGuard; simpa only [same.1, el2] using se h,
      fun h => by unfold VirtualGuard; simpa only [same.1, el2] using irq h,
      fun h => by unfold VirtualGuard; simpa only [same.1, el2] using fiq h⟩
  have physical : ∀ t mask, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedPhysicalInterrupts mask) t
      v ∧
      v.1 = false := by
    intro t mask same
    obtain ⟨v, kept⟩ := IntHookEl0.keeps_of_rframe
      (IntHookEl0.pendPhys_rframe s user.el0 user.noAArch32Above user.aa64el0 mask) t same
    have surveyRun := kept
    obtain ⟨out, result, _⟩ := surveyRun
    exact ⟨v, kept, physicalSurveyNoSError mask t v out result⟩
  suffices H : LeadFrom s (TakePendingInterrupts req) s (PendingArm s) from H (same_refl' s)
  unfold TakePendingInterrupts
  repeat (refine leadFrom_bind (fun _ => draw_keeps _ _) fun _ _ => ?_)
  refine leadFrom_bindv (fun e => a64 _ e) fun _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => virtual _ _ e) fun v _ ⟨se, irq, fiq⟩ => ?_
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => physical _ _ e) fun p _ noSE => ?_
  have vse := fun h => se (filter_true req.take_vSE v.1 h)
  have virq := fun h => irq (filter_true req.take_vIRQ v.2.1 h)
  have vfiq := fun h => fiq (filter_true req.take_vFIQ v.2.2 h)
  simp only [noSE, ite_self, Bool.false_or]
  generalize (if (!req.take_FIQ) = true then false else p.2.snd) = FIQ
  generalize (if (!req.take_IRQ) = true then false else p.2.fst) = IRQ
  generalize (if (!req.take_vSE) = true then false else v.fst) = vSE at vse ⊢
  generalize (if (!req.take_vFIQ) = true then false else v.2.snd) = vFIQ at vfiq ⊢
  generalize (if (!req.take_vIRQ) = true then false else v.2.fst) = vIRQ at virq ⊢
  cases FIQ <;> cases IRQ <;> cases vSE <;> cases vFIQ <;> cases vIRQ <;>
    simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, ite_true, ite_false,
      Bool.false_eq_true, pure_bind, bind_assoc]
  all_goals first
    | exact leadFrom_refl .quiet
    | (refine leadFrom_bindv (fun e => tme _ e) fun _ => ?_
       simp only [ite_true, ite_false, Bool.false_eq_true, pure_bind, bind_assoc]
       exact leadFrom_refl (by first
         | exact .physicalIrq
         | exact .physicalFiq
         | exact .virtualIrq (virq rfl)
         | exact .virtualFiq (vfiq rfl)
         | exact .virtualSError (vse rfl)))

end IsaWitness.Std.Exception

namespace IsaWitness.Std.UserView

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

private theorem selectedInterruptTaken (s before entry : IsaWitness.Std.State) (req : InterruptReq)
    (kind : Exception) (virtual : Bool) (el : BitVec 2) (record : ExceptionRecord) (off : Int)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (cfg : EntryLivenessConfig before.regs) (el0 : before.regs.PSTATE.EL = EL0)
    (selection : TakePendingInterrupts req s =
      (ordinaryInterruptCaller kind virtual req.iesb_req >>= fun _ => pure true) before)
    (route : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual req.iesb_req next before = next el record before.regs._PC
          off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨t, result⟩ :=
    ordinaryInterrupt_taken kind virtual req.iesb_req supported before entry el record
        before.regs._PC off
      cfg el0 route ctx quiet
  exact ⟨t, by simp only [selection, bind, EStateM.bind, result]⟩

/-- Feature configuration used by the EL0 pending-interrupt poll and its selected entry. -/
def CycleInterruptEntryConfig (r : Regs) : Prop :=
  EntryLivenessConfig r ∧ featureAt r .FEAT_NMI = false ∧
    featureAt r .FEAT_TME = false ∧ featureAt r .FEAT_RAS = true

/-- The poll returns false or completes the selected architectural exception. -/
theorem cyclePendingInterrupt_outcome (s : IsaWitness.Std.State) (req : InterruptReq)
    (phase : CycleExecReady s) (controls : CycleInterruptEntryConfig s.regs) :
    ∃ t, TakePendingInterrupts req s = .ok false t ∨
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨step, _⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨entryConfig, noNmi, noTme, ras⟩ := controls
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  obtain ⟨action, before, arm, same, result⟩ := guardedInterruptHook s req step.user noNmi noTme
  have user := userCtx_congr step.user same.1
  have beforeCfg : EntryLivenessConfig before.regs := same.1 ▸ entryConfig
  have halted : haltedAt before.regs = false := same.1 ▸ haltedAt_of_off step.off
  have ns : featureAt before.regs .FEAT_RME = false := same.1 ▸ noRme
  have tme : featureAt before.regs .FEAT_TME = false := same.1 ▸ noTme
  have beforeQuiet := catchQuiet_of_off s before step.off same
  have guard {route : BitVec 64 → BitVec 1} (proof : VirtualGuard s route) : VirtualGuard before
      route := by
    unfold VirtualGuard at *
    rwa [el2Enabled_congr s before same.1 step.user.noAArch32Above.2.2, same.1]
  have plainCtx {entry : IsaWitness.Std.State} {el : BitVec 2} (frame : Same before entry)
      (target : InterruptTarget entry el) : Iesb.EntryCtx el entry := by
    rcases target with ⟨higher, available, enabled⟩
    exact exceptionEntry_ctx_of_available entry entry (same_refl' entry)
        (userCtx_congr user frame.1)
      (frame.1 ▸ halted) (frame.1 ▸ ns) (frame.1 ▸ tme) el higher available enabled
  have plainQuiet {entry : IsaWitness.Std.State} (frame : Same before entry) : CatchQuiet entry :=
      by
    unfold CatchQuiet at *
    simpa only [frame.1] using beforeQuiet
  have firstLevel (entry : IsaWitness.Std.State) : InterruptTarget entry EL1 := by
    exact ⟨by decide, rfl, fun equal => by cases equal⟩
  have taken : action = pure false ∨ ∃ t, TakePendingInterrupts req s = .error
      (.User (.Error_ExceptionTaken ())) t :=
    by
    cases arm with
    | quiet => exact Or.inl rfl
    | physicalIrq =>
      obtain ⟨entry, el, record, frame, target, route⟩ :=
        physicalIRQCut before user.el0 user.noAArch32Above.2.2
      exact Or.inr (selectedInterruptTaken s before entry req .Exception_IRQ false el record 0x80
        (.inl rfl) beforeCfg user.el0 result route (plainCtx frame target) (plainQuiet frame))
    | physicalFiq =>
      obtain ⟨entry, el, record, frame, target, route⟩ :=
        physicalFIQCut before user.el0 user.noAArch32Above.2.2
      exact Or.inr (selectedInterruptTaken s before entry req .Exception_FIQ false el record 0x100
        (.inr (.inl rfl)) beforeCfg user.el0 result route (plainCtx frame target)
            (plainQuiet frame))
    | virtualIrq enabled =>
      obtain ⟨e2, tge, routed⟩ := guard enabled
      obtain ⟨entry, record, frame, route⟩ := virtualIRQCut before user.el0 e2 tge routed
      exact Or.inr (selectedInterruptTaken s before entry req .Exception_IRQ true EL1 record 0x80
        (.inl rfl) beforeCfg user.el0 result route (plainCtx frame (firstLevel entry))
            (plainQuiet frame))
    | virtualFiq enabled =>
      obtain ⟨e2, tge, routed⟩ := guard enabled
      obtain ⟨entry, record, frame, route⟩ := virtualFIQCut before user.el0 e2 tge routed
      exact Or.inr (selectedInterruptTaken s before entry req .Exception_FIQ true EL1 record 0x100
        (.inr (.inl rfl)) beforeCfg user.el0 result route (plainCtx frame (firstLevel entry))
            (plainQuiet frame))
    | virtualSError enabled =>
      obtain ⟨e2, tge, routed⟩ := guard enabled
      obtain ⟨entry, record, regs, route⟩ :=
        virtualSErrorCut before user.el0 user.noAArch32Above (same.1 ▸ ras) e2 tge routed
      have entryUser : Debug.UserCtx entry := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [regs]
        · exact user.el0
        · exact user.aarch64
        · exact user.noAArch32Above
        · exact user.securityEncoding
        · exact user.aa64el0
        · exact user.pmuCounters
      have entryQuiet : CatchQuiet entry := by
        unfold CatchQuiet at *
        rw [regs]
        exact beforeQuiet
      have ctx := exceptionEntry_ctx_of_halted entry entry (same_refl' entry) entryUser
        (by rw [regs]; exact halted) (by rw [regs]; exact ns) (by rw [regs]; exact tme)
        EL1 (Or.inl rfl) (fun equal => by cases equal)
      exact Or.inr
          (selectedInterruptTaken s before entry req .Exception_SError true EL1 record 0x180
        (.inr (.inr rfl)) beforeCfg user.el0 result route ctx entryQuiet)
  rcases taken with none | ⟨t, taken⟩
  · exact ⟨before, Or.inl (by rw [result, none]; rfl)⟩
  · exact ⟨t, Or.inr taken⟩

/-- Close the interrupt-entry obligation at the actual execution phase. -/
theorem cycleIntEntryNoME {I : IsaWitness.Std.State → Prop}
    (phase : ∀ s, I s → CycleExecReady s)
    (configured : ∀ s, I s → CycleInterruptEntryConfig s.regs) : IntEntryNoME I := by
  refine (intEntryNoME_iff I).2 fun req s start => ?_
  obtain ⟨state, normal | taken⟩ :=
    cyclePendingInterrupt_outcome s req (phase s start) (configured s start)
  · exact noME_of_ok normal
  · refine noME_iff.2 fun err out failed => ?_
    rw [taken] at failed
    cases failed
    exact ⟨_, rfl⟩

/-- Fetch, execution-handler, and pending-interrupt exception entry exclude model errors. -/
theorem cycleExceptionEntryNoME {I : State → Prop}
    (phase : ∀ s, I s → CycleExecReady s)
    (synchronous : ∀ s, I s → ∃ f, UserReady f s ∧ CycleSynchronousEntryConfig s.regs)
    (interrupt : ∀ s, I s → CycleInterruptEntryConfig s.regs)
    (fetchMem : ∀ s, I s → FetchScope s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      FetchPhysicalBacking s c) :
    ExcEntryNoME I ∧ IntEntryNoME I :=
  ⟨cycleExcEntryNoME phase synchronous fetchMem, cycleIntEntryNoME phase interrupt⟩

end IsaWitness.Std.UserView

end
