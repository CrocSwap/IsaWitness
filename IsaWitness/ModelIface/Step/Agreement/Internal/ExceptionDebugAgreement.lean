/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAccessAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionVectorAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.ExceptionDebugAgreementDefs
import IsaWitness.ModelIface.Step.ExceptionDebugAgreementDefs
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionDebugAgreementPart3
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionDebugAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel agree_mono')
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

@[expose] public section

private theorem promote {α : Type} {p : SailM α} {V : List Loc}
    (hp : EnableAgreement p) (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs p :=
  actionRequires_run hp mem

private theorem fullTxn (cause : TMFailure) : EnableAgreement (FailTransaction cause false) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact IsaWitness.Std.UserView.failTransactionFull_agreement
    (fun l h => mem l (List.mem_append_left _ (List.mem_append_right _ h))) cause false false _

theorem coversRegime {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ IsaWitness.Std.UserView.regimeReads, l ∈ V := useEnableRegimeReads mem

theorem coversPstate {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V := useEnablePStateReads mem

theorem coversTxn {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ IsaWitness.Std.UserView.failTransactionReads, l ∈ V :=
  fun l h => mem l (List.mem_append_left _ (List.mem_append_right _ h))

theorem coversVectors {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ IsaWitness.Std.UserView.ExceptionVectorAgreement.vectorReads, l ∈ V :=
  fun l h => mem l (List.mem_append_right _ h)

theorem txnFailure {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (cause : TMFailure) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (FailTransaction cause false) :=
  promote (fullTxn cause) mem

theorem usingA32 {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (UsingAArch32 ())
        :=
  promote (EnableAuto.ArmFull.Functions.UsingAArch32 ()) mem

theorem catchEntry {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (CheckExceptionCatch true) :=
  promote (checkExceptionCatchQuery true
           (haltQuery (fullTxn .TMFailure_DBG) DebugHalt_ExceptionCatch false)) mem

theorem debugEntry {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2)
    (e : ExceptionRecord) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_TakeExceptionInDebugState el e) :=
      by
  have gpr : EnableAgreement (AArch64_MaybeZeroRegisterUppers ()) := by
    show ActionRequires enableReads _
    unfold ActionRequires
    intro v sub
    exact IsaWitness.Std.UserView.ExceptionVectorAgreement.gprUpper
      (fun l h => sub l (List.mem_append_right _ h)) (usingA32 sub)
  have reset : EnableAgreement (ResetSVEState ()) := by
    show ActionRequires enableReads _
    unfold ActionRequires
    intro v sub
    exact IsaWitness.Std.UserView.ExceptionVectorAgreement.reset
        (fun l h => sub l (List.mem_append_right _ h))
  have sve (el : BitVec 2) : EnableAgreement (MaybeZeroSVEUppers el) := by
    show ActionRequires enableReads _
    unfold ActionRequires
    intro v sub
    exact IsaWitness.Std.UserView.ExceptionVectorAgreement.sveUpper
        (fun l h => sub l (List.mem_append_right _ h)) el
  exact promote (debugEntryQuery el e fullTxn gpr reset sve) mem

theorem halted {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (Halted ()) :=
  promote (EnableAuto.ArmFull.Functions.Halted ()) mem

theorem sctlr {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (SCTLR_read el) :=
  promote (EnableAuto.ArmFull.Functions.SCTLR_read el) mem

theorem sctlrCurrent {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (SCTLR_read__1 ())
        :=
  promote (EnableAuto.ArmFull.Functions.SCTLR_read__1 ()) mem

theorem savedPsr {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
      (GetPSRFromPSTATE .AArch64_NonDebugState 64) := promote (psrQuery _ 64) mem

theorem report {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (e : ExceptionRecord)
    (el : BitVec 2) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_ReportException e el) :=
  promote (reportExceptionQuery e el) mem

theorem vbar {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (VBAR_read el) :=
  promote (EnableAuto.ArmFull.Functions.VBAR_read el) mem

theorem vbarCurrent {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (VBAR_read__1 ())
        :=
  promote (vbarCurrentQuery ()) mem

theorem exlock {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (GetCurrentEXLOCKEN ()) :=
  promote (EnableAuto.ArmFull.Functions.GetCurrentEXLOCKEN ()) mem

theorem spsr {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (value : BitVec 64) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (SPSR_set value)
        :=
  promote (spsrWriteQuery value) mem

theorem elr {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (value : BitVec 64) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (ELR_set__1 value)
        :=
  promote (elrWriteQuery value) mem

theorem haltExecution {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V)
    (reason : BitVec 6) (async : Bool) :
    ActionAgreement V SameNonRegs (Halt__1 reason async) :=
  promote (haltQuery (fullTxn .TMFailure_DBG) reason async) mem

end
end IsaWitness.Std.UserView.ExceptionDebugAgreement
