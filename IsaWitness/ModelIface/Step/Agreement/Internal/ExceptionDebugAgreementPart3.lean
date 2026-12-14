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
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionDebugAgreementPart2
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

theorem EnableAuto.ArmFull.Functions.EDSCR_read (u : Unit) : EnableAgreement (EDSCR_read u) := by
  cases u
  unfold _root_.ArmFull.Functions.EDSCR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.Halted (u : Unit) : EnableAgreement (Halted u) := by
  cases u
  unfold _root_.ArmFull.Functions.Halted
  entry_step

theorem EnableAuto.ArmFull.Functions.DBGPRCR_read (u : Unit) : EnableAgreement (DBGPRCR_read u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.DBGPRCR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.DBGOSDLR_read (u : Unit) : EnableAgreement (DBGOSDLR_read u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.DBGOSDLR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.DoubleLockStatus (u : Unit) : EnableAgreement
    (DoubleLockStatus u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.DoubleLockStatus
  entry_step

theorem EnableAuto.ArmFull.Functions.ExternalInvasiveDebugEnabled (u : Unit) : EnableAgreement
    (ExternalInvasiveDebugEnabled u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ExternalInvasiveDebugEnabled
  entry_step

theorem EnableAuto.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled (u : Unit) : EnableAgreement
    (ExternalSecureInvasiveDebugEnabled u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled
  entry_step

theorem EnableAuto.ArmFull.Functions.ExternalRealmInvasiveDebugEnabled (u : Unit) : EnableAgreement
    (ExternalRealmInvasiveDebugEnabled u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ExternalRealmInvasiveDebugEnabled
  entry_step

theorem EnableAuto.ArmFull.Functions.ExternalRootInvasiveDebugEnabled (u : Unit) : EnableAgreement
    (ExternalRootInvasiveDebugEnabled u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ExternalRootInvasiveDebugEnabled
  entry_step

theorem EnableAuto.ArmFull.Functions.HaltingAllowed (u : Unit) : EnableAgreement (HaltingAllowed u)
    :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaltingAllowed
  entry_step

theorem EnableAuto.ArmFull.Functions.EDECCR_read (u : Unit) : EnableAgreement (EDECCR_read u) := by
  cases u
  unfold _root_.ArmFull.Functions.EDECCR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.SCR_GEN_read (u : Unit) : EnableAgreement (SCR_GEN_read u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.SCR_GEN_read
  entry_step

theorem EnableAuto.ArmFull.Functions.GetCurrentEXLOCKEN (u : Unit) : EnableAgreement
    (GetCurrentEXLOCKEN u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.GetCurrentEXLOCKEN
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveIESB (u : Unit) : EnableAgreement (HaveIESB u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveIESB
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveDoubleFaultExt (u : Unit) : EnableAgreement
    (HaveDoubleFaultExt u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaveDoubleFaultExt
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveTME (u : Unit) : EnableAgreement (HaveTME u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveTME
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveExtendedECDebugEvents (u : Unit) : EnableAgreement
    (HaveExtendedECDebugEvents u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaveExtendedECDebugEvents
  entry_step

theorem EnableAuto.ArmFull.Functions.EndOfInstruction (u : Unit) : EnableAgreement
    (EndOfInstruction u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.EndOfInstruction
  entry_step

theorem EnableAuto.ArmFull.Functions.EDSCR_write (data : BitVec 32) : EnableAgreement
    (EDSCR_write data) :=
  by
  unfold _root_.ArmFull.Functions.EDSCR_write
  entry_step

theorem EnableAuto.ArmFull.Functions.DLR_write (data : BitVec 32) : EnableAgreement (DLR_write data)
    :=
  by
  unfold _root_.ArmFull.Functions.DLR_write
  entry_step

theorem EnableAuto.ArmFull.Functions.DSPSR_write (data : BitVec 32) : EnableAgreement
    (DSPSR_write data) :=
  by
  unfold _root_.ArmFull.Functions.DSPSR_write
  entry_step

theorem EnableAuto.ArmFull.Functions.DSPSR2_write (data : BitVec 32) : EnableAgreement
    (DSPSR2_write data) :=
  by
  unfold _root_.ArmFull.Functions.DSPSR2_write
  entry_step

theorem EnableAuto.ArmFull.Functions.SCTLR_read (el : BitVec 2) : EnableAgreement (SCTLR_read el) :=
  by
  unfold _root_.ArmFull.Functions.SCTLR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.SCTLR_read__1 (u : Unit) : EnableAgreement (SCTLR_read__1 u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.SCTLR_read__1
  entry_step

theorem EnableAuto.ArmFull.Functions.UpdateEDSCRFields (u : Unit) :
    EnableAgreement (UpdateEDSCRFields u) := by
  cases u
  unfold _root_.ArmFull.Functions.UpdateEDSCRFields
  entry_step

theorem EnableAuto.ArmFull.Functions.ThisInstrAddr (n : Nat) : EnableAgreement (ThisInstrAddr n) :=
  by
  unfold _root_.ArmFull.Functions.ThisInstrAddr
  entry_step

theorem EnableAuto.ArmFull.Functions.GetPSRFromPSTATE (target : ExceptionalOccurrenceTargetState)
    (n : Nat) :
    EnableAgreement (GetPSRFromPSTATE target n) := psrQuery target n

theorem EnableAuto.ArmFull.Functions.SPSR_set (v : BitVec 64) : EnableAgreement (SPSR_set v) :=
  spsrWriteQuery v

theorem EnableAuto.ArmFull.Functions.ELR_set__1 (v : BitVec 64) : EnableAgreement (ELR_set__1 v) :=
  elrWriteQuery v

theorem EnableAuto.ArmFull.Functions.AArch64_ReportException (e : ExceptionRecord) (el : BitVec 2) :
    EnableAgreement (AArch64_ReportException e el) := reportExceptionQuery e el

theorem haltQuery
    (tx : EnableAgreement (FailTransaction .TMFailure_DBG false))
    (reason : BitVec 6) (async : Bool) : EnableAgreement (Halt__1 reason async) := by
  unfold Halt__1
  repeat'
    first
    | (ev_head FailTransaction; exact tx)
    | rl_heads enableAgreementClosed resolving enable_read
    | ev_known_i IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
    | (ev_head ArmFull.writeReg; debug_write)
    | (ev_head PreSail.writeReg; debug_write)
    | (ev_head ArmFull.assert;
        exact IsaWitness.Std.Kit.Closure.RL.assertG enableAgreementClosed _ _)
    | ev_unfold_head
    | rl_prims enableAgreementClosed resolving enable_read
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem checkExceptionCatchQuery (onEntry : Bool)
    (halt : EnableAgreement (Halt DebugHalt_ExceptionCatch)) :
    EnableAgreement (CheckExceptionCatch onEntry) := by
  unfold CheckExceptionCatch
  repeat'
    first
    | (ev_head Halt; exact halt)
    | rl_heads enableAgreementClosed resolving enable_read
    | ev_known_i IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
    | (ev_head ArmFull.writeReg; debug_write)
    | (ev_head PreSail.writeReg; debug_write)
    | (ev_head ArmFull.assert;
        exact IsaWitness.Std.Kit.Closure.RL.assertG enableAgreementClosed _ _)
    | ev_unfold_head
    | rl_prims enableAgreementClosed resolving enable_read
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem debugEntryQuery (el : BitVec 2) (e : ExceptionRecord)
    (txn : ∀ cause, EnableAgreement (FailTransaction cause false))
    (gpr : EnableAgreement (AArch64_MaybeZeroRegisterUppers ()))
    (reset : EnableAgreement (ResetSVEState ()))
    (sve : ∀ el, EnableAgreement (MaybeZeroSVEUppers el)) :
    EnableAgreement (AArch64_TakeExceptionInDebugState el e) := by
  unfold AArch64_TakeExceptionInDebugState
  repeat'
    first
    | (ev_head FailTransaction; exact txn _)
    | (ev_head AArch64_MaybeZeroRegisterUppers; exact gpr)
    | (ev_head ResetSVEState; exact reset)
    | (ev_head MaybeZeroSVEUppers; exact sve _)
    | rl_heads enableAgreementClosed resolving enable_read
    | (ev_head SPSR_set; exact spsrWriteQuery _)
    | ev_known_i IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
    | (ev_head ArmFull.writeReg; debug_write)
    | (ev_head PreSail.writeReg; debug_write)
    | (ev_head ArmFull.assert;
        exact IsaWitness.Std.Kit.Closure.RL.assertG enableAgreementClosed _ _)
    | ev_unfold_head
    | rl_prims enableAgreementClosed resolving enable_read
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])


end
end IsaWitness.Std.UserView.ExceptionDebugAgreement
