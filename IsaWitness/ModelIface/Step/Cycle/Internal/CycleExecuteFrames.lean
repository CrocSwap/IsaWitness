/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddress
public import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePre
public import IsaWitness.ModelIface.Step.Cycle.Internal.CyclePmuFrame
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Frame.Internal.WkReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-! Successful fetch and the instruction setup preserve the state needed by decode.
The readiness patch covers only the model's fetch, PMU, SPE and instruction scratch
writes. Debug controls read by the readiness queries are kept separately. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Tools.FootprintFrame
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Drive (Same)
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace IsaWitness.Std.UserView.CycleExecuteFrames

#replay_table wk_BookKeep [
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.BranchRecordAllowed,
    #[4, 44, 5, 1, 4, 45, 5, 1, 4, 5, 44, 1, 5, 4, 45, 4, 45, 1, 4, 4, 44, 5, 4, 45, 4, 1, 5, 1,
      4, 44, 4, 1, 5, 4, 45, 1, 1, 1, 5, 1, 2, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 4, 44, 5, 4,
      45, 1, 1, 5, 4, 45, 1, 4, 45, 1, 4, 47, 48]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.C27bSelect,
    #[39, 2, 20, 2, 2, 2, 20, 35, 2, 2, 2, 23, 2, 23, 2, 20, 29, 52, 20, 20, 29, 47, 30, 29, 54,
      2, 20, 2, 2, 2, 20, 35, 2, 2, 21, 20, 21, 20, 40, 23, 2, 23, 2, 23, 20, 23, 2, 23, 2, 23,
      20, 29, 44, 23]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.C27bSimpleAllowed,
    #[5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 5, 5, 5, 4, 44, 1, 1, 1, 5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.ConstrainUnpredictableBits,
    #[2, 5, 4, 52, 2, 4, 2, 2, 2, 4, 36, 2, 2, 4, 5, 44, 1, 2, 4, 1, 2, 1, 2, 1, 4, 44, 4, 4, 47,
      44, 1, 4, 4, 47, 44, 4, 4, 47, 10, 48, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.CurrentSecurityState,
    #[4, 45, 44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.EDECCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.EDSCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.EL2Enabled,
    #[4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 4, 44, 1, 3, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.ELStateUsingAArch32,
    #[4, 4, 47, 48, 4, 4, 47, 48, 4, 44, 38, 38, 2, 2, 4, 52, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.ELStateUsingAArch32K,
    #[4, 44, 5, 1, 5, 1, 4, 44, 5, 1, 4, 44, 2, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 2, 0, 5, 1,
      4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3, 3, 4, 1, 3, 4, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1,
      1, 5, 4, 4, 4, 44, 5, 4, 45, 4, 45, 1, 1, 1, 3, 4, 1, 3, 5, 4, 5, 1, 4, 44, 5, 4, 45, 1, 1,
      3, 4, 1, 3, 4, 5, 4, 45, 5, 4, 45, 2, 1, 2, 1, 2, 1, 38, 38, 4, 5, 44, 1, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.ELUsingAArch32,
    #[4, 44, 44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.EffectiveSCR_EL3_NS,
    #[4, 44, 5, 1, 4, 44, 5, 1, 4, 45, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HasArchVersion,
    #[38, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45,
      38, 45, 38, 45, 38, 45, 38, 45]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveAArch32,
    #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveAArch32EL,
    #[5, 44, 5, 44, 5, 44, 44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveAArch64,
    #[4, 44, 2, 0, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 4, 1, 3, 4, 44, 3]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveBRBEv1p1,
    #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveECVExt,
    #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveEL,
    #[5, 1, 5, 4, 44, 5, 1, 44, 4, 44, 5, 1, 44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveMTEAsymFaultExt,
    #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveRME,
    #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveSecureEL2Ext,
    #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveSecureState,
    #[4, 44, 5, 44, 4, 4, 44, 5, 4, 44, 1, 1, 2, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveStatisticalProfiling,
    #[44]),
  (
    IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveStatisticalProfilingv1p2
    , #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HaveVirtHostExt,
    #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.HighestEL,
    #[4, 44, 5, 1, 4, 44, 2, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.ImpDefBool,
    #[5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 45, 5, 1, 5, 45, 5,
      4, 44, 4, 1, 5, 1, 4, 44, 1, 5, 4, 44, 1, 5, 4, 44, 1, 5, 4, 44, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 45, 5, 45, 5, 4, 45, 5, 45, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 45, 5,
      45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 45, 5, 45, 5, 1, 5, 45,
      5, 45, 5, 4, 45, 4, 1, 5, 4, 45, 1, 1, 5, 4, 45, 4, 1, 5, 4, 45, 1, 1, 5, 45, 5, 45, 5, 45,
      5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 45, 5, 45, 5, 45, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 45, 5, 45, 5, 45, 5,
      45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 45, 5, 1, 5, 45, 5, 45, 5, 45, 5, 1, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 44, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 45, 5, 1, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 4, 44, 1, 5, 1, 5, 1, 5,
      1, 5, 45, 5, 45, 5, 4, 4, 45, 5, 1, 45, 1, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45,
      5, 1, 5, 45, 5, 1, 5, 1, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 4, 50, 50]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.IsFeatureImplemented,
    #[4, 45, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.IsSecureBelowEL3,
    #[4, 44, 5, 4, 44, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1, 5, 1, 44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.IsSecureEL2Enabled,
    #[4, 4, 44, 5, 44, 1, 5, 4, 44, 5, 4, 4, 44, 4, 1, 5, 4, 45, 1, 1, 2, 1, 44, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.ProfilingBufferEnabled,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 44, 5, 1, 4, 44, 38, 38, 2, 2, 4, 4, 47, 48, 4, 44, 4, 5, 4,
      45, 4, 44, 2, 1, 4, 45, 2, 1, 4, 4, 47, 48, 2, 4, 44, 4, 1, 4, 1, 2, 0, 5, 4, 45, 1, 1, 5,
      4, 4, 45, 1, 3, 4, 1, 3]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.ProfilingBufferOwner,
    #[4, 4, 47, 44, 4, 44, 4, 5, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 4, 45, 2, 4, 5, 1, 4, 44, 4,
      1, 1, 5, 4, 44, 38, 38, 1, 1, 4, 45, 2, 1, 2, 2, 1, 4, 44, 2, 1, 4, 4, 47, 48, 4, 4, 44, 5,
      5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 1, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.SCR_GEN_read,
    #[4, 44, 4, 52, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 2, 1, 45, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.SecureOnlyImplementation,
    #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.SecurityStateAtEL,
    #[39, 20, 20, 29, 47, 29, 48, 20, 29, 44, 2, 0, 20, 29, 44, 21, 20, 29, 44, 2, 23, 21, 23,
      20, 21, 23, 29, 44, 20, 29, 52, 20, 29, 44, 21, 20, 29, 45, 2, 23, 20, 29, 45, 2, 23, 21,
      20, 21, 40, 20, 29, 45, 20, 29, 44, 2, 38, 60, 22, 61, 37, 37, 20, 29, 44, 21, 40, 29, 44,
      22, 61, 37, 37, 40, 22, 61, 37, 37, 40, 0, 29, 44, 3, 3]),
  (
    IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.StatisticalProfilingEnabled
    , #[4, 45, 44]),
  (
    IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.StatisticalProfilingEnabled__1
    , #[4, 4, 47, 48, 4, 4, 47, 44, 4, 4, 44, 4, 1, 2, 0, 5, 1, 4, 44, 1, 5, 4, 1, 3, 4, 44, 3,
      5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 4, 44, 38, 38, 2, 2, 4, 5, 1, 4, 44, 1, 5, 1, 4, 4, 47, 48,
      2, 4, 5, 4, 44, 1, 5, 4, 45, 2, 1, 5, 4, 45, 2, 1, 5, 5, 4, 45, 1, 4, 45, 1, 1, 1]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.Unreachable,
    #[4, 50, 50]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.UsingAArch32,
    #[4, 45, 2, 4, 44, 2, 0, 4, 44, 2, 0, 1, 5, 4, 52, 3, 3, 5, 4, 52, 3, 3]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.__IMPDEF_boolean,
    #[44]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.__UNKNOWN_boolean,
    #[4, 47, 48]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.undefined_Constraint,
    #[53]),
  (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.undefined_SecurityState,
    #[53])]

def instructionTemps : List Loc :=
  [.field .__BranchTaken, .bBool .__ExclusiveMonitorSet, .field .__ThisInstrEnc,
   .bBitVec_32 .__ThisInstr, .bBitVec_4 .__currentCond,
   .bBool .__InstructionStep, .field .BTypeCompatible, .bBool .InGuardedPage]

/-- The writable bookkeeping fields that do not affect the readiness queries. -/
def bookkeepingReg : RegisterRef Regs Regs where
  get := id
  set := fun replacement original => { original with
    PMUEventAccumulator := replacement.PMUEventAccumulator
    SPESampleOpType := replacement.SPESampleOpType
    __BranchTaken := replacement.__BranchTaken
    __ThisInstrEnc := replacement.__ThisInstrEnc
    BTypeCompatible := replacement.BTypeCompatible
    bank_Bool := original.bank_Bool
      |>.set .__last_branch_valid (replacement.bank_Bool .__last_branch_valid)
      |>.set .SPESampleSubclassValid (replacement.bank_Bool .SPESampleSubclassValid)
      |>.set .SPESamplePreviousBranchAddressValid
          (replacement.bank_Bool .SPESamplePreviousBranchAddressValid)
      |>.set .__ExclusiveMonitorSet (replacement.bank_Bool .__ExclusiveMonitorSet)
      |>.set .__InstructionStep (replacement.bank_Bool .__InstructionStep)
      |>.set .InGuardedPage (replacement.bank_Bool .InGuardedPage)
    bank_BitVec_2 := original.bank_BitVec_2
      |>.set .SPESampleClass (replacement.bank_BitVec_2 .SPESampleClass)
    bank_BitVec_4 := original.bank_BitVec_4
      |>.set .__currentCond (replacement.bank_BitVec_4 .__currentCond)
    bank_BitVec_8 := original.bank_BitVec_8
      |>.set .SPESampleSubclass (replacement.bank_BitVec_8 .SPESampleSubclass)
    bank_BitVec_32 := original.bank_BitVec_32
      |>.set .__ThisInstr (replacement.bank_BitVec_32 .__ThisInstr)
    bank_BitVec_64 := original.bank_BitVec_64
      |>.set .SPESampleEvents (replacement.bank_BitVec_64 .SPESampleEvents)
      |>.set .PMICNTR_EL0 (replacement.bank_BitVec_64 .PMICNTR_EL0)
      |>.set .PMOVSSET_EL0 (replacement.bank_BitVec_64 .PMOVSSET_EL0)
      |>.set .PMOVSCLR_EL0 (replacement.bank_BitVec_64 .PMOVSCLR_EL0)
      |>.set .PMCCNTR_EL0 (replacement.bank_BitVec_64 .PMCCNTR_EL0)
    bank_Vector_BitVec_64_32 := original.bank_Vector_BitVec_64_32
      |>.set .SPESampleAddress (replacement.bank_Vector_BitVec_64_32 .SPESampleAddress)
      |>.set .PMEVCNTR_EL0 (replacement.bank_Vector_BitVec_64_32 .PMEVCNTR_EL0)
    bank_Vector_Bool_32 := original.bank_Vector_Bool_32
      |>.set .SPESampleAddressValid (replacement.bank_Vector_Bool_32 .SPESampleAddressValid) }

write_keep BookKeep : bookkeepingReg

#prop_gen ArmFull.Functions.EDSCR_read BookKeep IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto
    by
  wk_replay BookKeep IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto
#prop_gen ArmFull.Functions.EDECCR_read BookKeep IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto
    by
  wk_replay BookKeep IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled BookKeep
    IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto by
  wk_replay BookKeep IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed BookKeep
    IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto by
  wk_replay BookKeep IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto

theorem stepReady_bookkeeping (s : State) (r : Regs) (h : StepReady s) :
    StepReady (W bookkeepingReg r s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact CycleAddress.answers_write
      ((BookKeep.iff _).1
       (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.EDSCR_read _)) s r
       edscr
  · exact CycleAddress.answers_write
      ((BookKeep.iff _).1
       (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.EDECCR_read _)) s r
       h.off.noHalt.edeccr
  · exact CycleAddress.answers_write
      ((BookKeep.iff _).1
       (
        IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.StatisticalProfilingEnabled
        _))
      s r h.off.speOff
  · exact CycleAddress.answers_write
      ((BookKeep.iff _).1
       (IsaWitness.Std.UserView.CycleExecuteFrames.BookAuto.ArmFull.Functions.BranchRecordAllowed
        _))
      s r h.off.brbeOff

def readinessDebug (s : State) : BitVec 32 × BitVec 64 × BitVec 64 :=
  (Register._EDSCR.get s.regs, Register.BRBFCR_EL1.get s.regs, Register.BRBTS_EL1.get s.regs)

source_projection_frame spePre_readinessDebug : fun (_ : Unit) => SPEPreExecution ()
    using readinessDebug

theorem ambientPatch {before after : Regs}
    (frame : Footprint.restore CycleAmbient before after = before)
    (ed : Register._EDSCR.get after = Register._EDSCR.get before)
    (br : Register.BRBFCR_EL1.get after = Register.BRBFCR_EL1.get before)
    (bt : Register.BRBTS_EL1.get after = Register.BRBTS_EL1.get before) :
    bookkeepingReg.set after before = after := by
  have rev : Footprint.restore CycleAmbient after before = after := by
    calc
      _ = Footprint.restore CycleAmbient after (Footprint.restore CycleAmbient before after) := by
        rw [frame]
      _ = after := by rw [Exception.restore_restore _ Debug.Off.cycleAmbient_pairwise,
        Exception.restore_self]
  calc
    _ = Footprint.restore instructionTemps after (Footprint.restore CycleAmbient after before) := by
      have ed' : after.bank_BitVec_32 ._EDSCR = before.bank_BitVec_32 ._EDSCR := ed
      have br' : after.bank_BitVec_64 .BRBFCR_EL1 = before.bank_BitVec_64 .BRBFCR_EL1 := br
      have bt' : after.bank_BitVec_64 .BRBTS_EL1 = before.bank_BitVec_64 .BRBTS_EL1 := bt
      simp only [bookkeepingReg, instructionTemps, Footprint.restore, CycleAmbient,
        List.foldl_cons, List.foldl_nil, Loc.copy, ed', br', bt', LocAlg.regmap_set_self]
      footprint_frame_ext
    _ = after := by rw [rev, Exception.restore_self]

/-- The implementation and security control observations used by the downstream epilogue. -/
def cycleConfig (r : Regs) := (r.FeatureImpl, Register.SCR_EL3.get r)

theorem cycleConfig_eq (r : Regs) : cycleConfig r = (r.FeatureImpl, Register.SCR_EL3.get r) := by
  unfold cycleConfig
  rfl

private theorem ready_and_config_of_quiet {s t : State} (h : StepReady s) (mem : t.mem = s.mem)
    (tags : t.tags = s.tags) (events : t.events = s.events)
    (regs : Footprint.restore CycleAmbient s.regs t.regs = s.regs)
    (debug : readinessDebug t = readinessDebug s) :
    StepReady t ∧ cycleConfig t.regs = cycleConfig s.regs := by
  have patch := ambientPatch regs (congrArg Prod.fst debug) (congrArg (fun q => q.2.1) debug)
    (congrArg (fun q => q.2.2) debug)
  have ready := stepReady_of_same (s := W bookkeepingReg t.regs s)
    ⟨patch.symm, mem, tags, events⟩ (stepReady_bookkeeping _ _ h)
  exact ⟨ready, by rw [← patch]; rfl⟩

theorem stepReady_of_quiet {s t : State} (h : StepReady s) (mem : t.mem = s.mem)
    (tags : t.tags = s.tags)
    (events : t.events = s.events) (regs : Footprint.restore CycleAmbient s.regs t.regs = s.regs)
    (debug : readinessDebug t = readinessDebug s) : StepReady t :=
  (ready_and_config_of_quiet h mem tags events regs debug).1

theorem pmu_ready_config (s : State) (h : StepReady s) (ev : BitVec 16) :
    ∃ t, PMUEvent ev s = .ok () t ∧ StepReady t ∧ cycleConfig t.regs = cycleConfig s.regs := by
  obtain ⟨t, result, mem, tags, events, _, regs⟩ := Debug.Off.pmu_quiet s h.off h.user ev
  have debug := success_projection readinessDebug _ (pmu_readinessDebug ev) s t () result
  exact ⟨t, result, ready_and_config_of_quiet h mem tags events regs debug⟩

/-- The event succeeds and keeps all instruction-phase readiness, including with counters enabled.
    -/
theorem pmu_ready (s : State) (h : StepReady s) (ev : BitVec 16) :
    ∃ t, PMUEvent ev s = .ok () t ∧ StepReady t := by
  obtain ⟨t, result, ready, _⟩ := pmu_ready_config s h ev
  exact ⟨t, result, ready⟩

private theorem spePre_ready_config (s : State) (h : StepReady s) :
    ∃ t, SPEPreExecution () s = .ok () t ∧ StepReady t ∧ cycleConfig t.regs = cycleConfig s.regs :=
      by
  obtain ⟨t, result, mem, tags, events, _, regs⟩ := Debug.Off.spePre_quiet s h.off
  have debug := success_projection readinessDebug _ (spePre_readinessDebug ()) s t () result
  exact ⟨t, result, ready_and_config_of_quiet h mem tags events regs debug⟩

theorem spePre_ready (s : State) (h : StepReady s) :
    ∃ t, SPEPreExecution () s = .ok () t ∧ StepReady t := by
  obtain ⟨t, result, ready, _⟩ := spePre_ready_config s h
  exact ⟨t, result, ready⟩

def midFlags (s : State) : State :=
  W Register.__ExclusiveMonitorSet false (W Register.__BranchTaken false s)

def recordInstr (s : State) (enc : __InstrEnc) (opcode : BitVec 32) (cond : BitVec 4) : State :=
  W Register.__currentCond cond (W Register.__ThisInstr opcode (W Register.__ThisInstrEnc enc s))

theorem midFlags_ready (s : State) (h : StepReady s) : StepReady (midFlags s) := by
  have same : W bookkeepingReg (midFlags s).regs s = midFlags s := by
    simp [W, bookkeepingReg, midFlags, Register.__ExclusiveMonitorSet, Register.__BranchTaken,
          Regs.ref_Bool,
      LocAlg.regmap_set_self]
    all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
  rw [← same]
  exact stepReady_bookkeeping _ _ h

theorem recordInstr_ready (s : State) (enc : __InstrEnc) (opcode : BitVec 32) (cond : BitVec 4)
    (h : StepReady s) : StepReady (recordInstr s enc opcode cond) := by
  have same : W bookkeepingReg (recordInstr s enc opcode cond).regs s = recordInstr s enc opcode
      cond :=
    by
    simp [W, bookkeepingReg, recordInstr, Register.__currentCond, Register.__ThisInstr,
          Register.__ThisInstrEnc,
      Regs.ref_BitVec_4, Regs.ref_BitVec_32, LocAlg.regmap_set_self]
  rw [← same]
  exact stepReady_bookkeeping _ _ h

private theorem defaultCondition (s : State) (enc : __InstrEnc) :
    ∃ c, __DefaultCond enc s = .ok c (bumpState 7631 s) := by
  let t := bumpState 7631 s
  have init : (do let l ← occLabel 7631; undefined_bitvector_at l 4 : SailM (BitVec 4)) s =
      .ok (oracleChoiceSource.chooseAt (.bitvector 4) (nextLabel 7631 s) t.choiceState) t := rfl
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok t.regs.PSTATE t := rfl
  have body : Runs (__DefaultCond enc) s (fun _ u => u = t) := by
    unfold __DefaultCond
    refine Runs.bind ⟨_, t, init, ?_⟩
    refine Runs.bind ?_
    apply Runs.ite
    · intro _
      refine Runs.pure ?_
      exact Runs.pure rfl
    · intro _
      refine Runs.bind ⟨t.regs.PSTATE, t, read, ?_⟩
      refine Runs.pure ?_
      apply Runs.ite
      · intro _
        exact Runs.pure rfl
      · intro _
        exact Runs.bind ⟨t.regs.PSTATE, t, read, Runs.pure rfl⟩
  obtain ⟨c, u, result, same⟩ := body
  rw [same] at result
  exact ⟨c, result⟩

theorem defaultCond_ready (s : State) (enc : __InstrEnc) (h : StepReady s) :
    ∃ c t, __DefaultCond enc s = .ok c t ∧ StepReady t ∧ t.regs = s.regs := by
  obtain ⟨c, result⟩ := defaultCondition s enc
  exact ⟨c, _, result, stepReady_of_same (s := s) ⟨rfl, rfl, rfl, rfl⟩ h, rfl⟩

/-- The full setup between fetch and decode succeeds and keeps instruction readiness. -/
theorem userMid_ready_config (s : State) (enc : __InstrEnc) (opcode : BitVec 32) (h : StepReady s) :
    ∃ t, userMid enc opcode s = .ok () t ∧ StepReady t ∧ cycleConfig t.regs = cycleConfig s.regs :=
      by
  have emulator : __CheckForEmulatorTermination enc opcode s = .ok () s := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) s =
        .ok none s := by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get s.regs) s = _
      rw [show Register.__emulator_termination_opcode.get s.regs = none from h.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, pmu, ha, configA⟩ := pmu_ready_config s h PMU_EVENT_INST_SPEC
  obtain ⟨cond, b, condition, hb, regsB⟩ := defaultCond_ready (midFlags a) enc (midFlags_ready a ha)
  obtain ⟨t, spe, ht, configT⟩ :=
    spePre_ready_config (recordInstr b enc opcode cond) (recordInstr_ready b enc opcode cond hb)
  have configRecord : cycleConfig (recordInstr b enc opcode cond).regs = cycleConfig b.regs := rfl
  have configFlags : cycleConfig (midFlags a).regs = cycleConfig a.regs := rfl
  have configB := (congrArg cycleConfig regsB).trans configFlags
  refine ⟨t, ?_, ht, configT.trans (configRecord.trans (configB.trans configA))⟩
  unfold userMid
  simp only [bind, EStateM.bind, emulator, pmu]
  change (((__DefaultCond enc) >>= fun c =>
    __SetThisInstrDetails enc opcode c >>= fun _ => SPEPreExecution ()) (midFlags a)) = _
  simp only [bind, EStateM.bind, condition]
  have details : __SetThisInstrDetails enc opcode cond b = .ok () (recordInstr b enc opcode cond) :=
    rfl
  rw [details]
  exact spe

theorem userMid_ready (s : State) (enc : __InstrEnc) (opcode : BitVec 32) (h : StepReady s) :
    ∃ t, userMid enc opcode s = .ok () t ∧ StepReady t := by
  obtain ⟨t, result, ready, _⟩ := userMid_ready_config s enc opcode h
  exact ⟨t, result, ready⟩

theorem fetchRegs_ready (s : State) (va : BitVec 64) (h : StepReady s) :
    StepReady {s with regs := fetchRegs s va} := by
  have same : W bookkeepingReg (fetchRegs s va) s = {s with regs := fetchRegs s va} := by
    simp [W, bookkeepingReg, fetchRegs, Register.__InstructionStep, Register.BTypeCompatible,
      Register.InGuardedPage, Regs.ref_Bool, LocAlg.regmap_set_self]
    all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
  rw [← same]
  exact stepReady_bookkeeping _ _ h

/-- A word supplied by the fetch view comes from the actual A64 fetch in a ready state. -/
theorem fetch_success_ready_config (s : State) (ready : StepReady s) (scope : FetchScope s)
    (w : BitVec 32) (word : fetchWord? s s.regs._PC = some w) :
    ∃ t, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t ∧
      StepReady t ∧ cycleConfig t.regs = cycleConfig s.regs := by
  obtain ⟨t, _, _, _, result, _, _, regs, _⟩ := fetchProducer s scope w word
  refine ⟨t, result, CycleReads.stepReady_same_regs regs (fetchRegs_ready s s.regs._PC ready), ?_⟩
  rw [regs]
  rfl

theorem fetch_success_ready (s : State) (ready : StepReady s) (scope : FetchScope s)
    (w : BitVec 32) (word : fetchWord? s s.regs._PC = some w) :
    ∃ t, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t ∧
        StepReady t :=
      by
  obtain ⟨t, result, step, _⟩ := fetch_success_ready_config s ready scope w word
  exact ⟨t, result, step⟩

end IsaWitness.Std.UserView.CycleExecuteFrames
end
