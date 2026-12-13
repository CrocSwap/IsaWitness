/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkStageOneFrame
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkNoUser
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Frame.Internal.WkReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Tools.FootprintFrame
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Drive (Same)
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace IsaWitness.Std.UserView.Decode.CacheWalk

#replay_table wk_WalkKeep [
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.BranchRecordAllowed,
    #[4, 44, 5, 1, 4, 45, 5, 1, 4, 5, 44, 1, 5, 4, 45, 4, 45, 1, 4, 4, 44, 5, 4, 45, 4, 1, 5, 1,
      4, 44, 4, 1, 5, 4, 45, 1, 1, 1, 5, 1, 2, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 4, 44, 5, 4,
      45, 1, 1, 5, 4, 45, 1, 4, 45, 1, 4, 47, 48]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.C27bSelect,
    #[39, 2, 20, 2, 2, 2, 20, 35, 2, 2, 2, 23, 2, 23, 2, 20, 29, 52, 20, 20, 29, 47, 30, 29, 54,
      2, 20, 2, 2, 2, 20, 35, 2, 2, 21, 20, 21, 20, 40, 23, 2, 23, 2, 23, 20, 23, 2, 23, 2, 23,
      20, 29, 44, 23]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.C27bSimpleAllowed,
    #[5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 5, 5, 5, 4, 44, 1, 1, 1, 5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.ConstrainUnpredictableBits,
    #[2, 5, 4, 52, 2, 4, 2, 2, 2, 4, 36, 2, 2, 4, 5, 44, 1, 2, 4, 1, 2, 1, 2, 1, 4, 44, 4, 4, 47,
      44, 1, 4, 4, 47, 44, 4, 4, 47, 10, 48, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.CurrentSecurityState,
    #[4, 45, 44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.EDECCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.EDSCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.EL2Enabled,
    #[4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 4, 44, 1, 3, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.ELStateUsingAArch32,
    #[4, 4, 47, 48, 4, 4, 47, 48, 4, 44, 38, 38, 2, 2, 4, 52, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.ELStateUsingAArch32K,
    #[4, 44, 5, 1, 5, 1, 4, 44, 5, 1, 4, 44, 2, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 2, 0, 5, 1,
      4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3, 3, 4, 1, 3, 4, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1,
      1, 5, 4, 4, 4, 44, 5, 4, 45, 4, 45, 1, 1, 1, 3, 4, 1, 3, 5, 4, 5, 1, 4, 44, 5, 4, 45, 1, 1,
      3, 4, 1, 3, 4, 5, 4, 45, 5, 4, 45, 2, 1, 2, 1, 2, 1, 38, 38, 4, 5, 44, 1, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.ELUsingAArch32,
    #[4, 44, 44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.EffectiveSCR_EL3_NS,
    #[4, 44, 5, 1, 4, 44, 5, 1, 4, 45, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HasArchVersion,
    #[38, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45,
      38, 45, 38, 45, 38, 45, 38, 45]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveAArch32,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveAArch32EL,
    #[5, 44, 5, 44, 5, 44, 44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveAArch64,
    #[4, 44, 2, 0, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 4, 1, 3, 4, 44, 3]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveBRBEv1p1,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveECVExt,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveEL,
    #[5, 1, 5, 4, 44, 5, 1, 44, 4, 44, 5, 1, 44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveMTEAsymFaultExt,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveRME,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveSecureEL2Ext,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveSecureState,
    #[4, 44, 5, 44, 4, 4, 44, 5, 4, 44, 1, 1, 2, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveStatisticalProfiling,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveStatisticalProfilingv1p2,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HaveVirtHostExt,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.HighestEL,
    #[4, 44, 5, 1, 4, 44, 2, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.ImpDefBool,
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
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.IsFeatureImplemented,
    #[4, 45, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.IsSecureBelowEL3,
    #[4, 44, 5, 4, 44, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1, 5, 1, 44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.IsSecureEL2Enabled,
    #[4, 4, 44, 5, 44, 1, 5, 4, 44, 5, 4, 4, 44, 4, 1, 5, 4, 45, 1, 1, 2, 1, 44, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.ProfilingBufferEnabled,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 44, 5, 1, 4, 44, 38, 38, 2, 2, 4, 4, 47, 48, 4, 44, 4, 5, 4,
      45, 4, 44, 2, 1, 4, 45, 2, 1, 4, 4, 47, 48, 2, 4, 44, 4, 1, 4, 1, 2, 0, 5, 4, 45, 1, 1, 5,
      4, 4, 45, 1, 3, 4, 1, 3]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.ProfilingBufferOwner,
    #[4, 4, 47, 44, 4, 44, 4, 5, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 4, 45, 2, 4, 5, 1, 4, 44, 4,
      1, 1, 5, 4, 44, 38, 38, 1, 1, 4, 45, 2, 1, 2, 2, 1, 4, 44, 2, 1, 4, 4, 47, 48, 4, 4, 44, 5,
      5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 1, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.SCR_GEN_read,
    #[4, 44, 4, 52, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 2, 1, 45, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.SecureOnlyImplementation,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.SecurityStateAtEL,
    #[39, 20, 20, 29, 47, 29, 48, 20, 29, 44, 2, 0, 20, 29, 44, 21, 20, 29, 44, 2, 23, 21, 23,
      20, 21, 23, 29, 44, 20, 29, 52, 20, 29, 44, 21, 20, 29, 45, 2, 23, 20, 29, 45, 2, 23, 21,
      20, 21, 40, 20, 29, 45, 20, 29, 44, 2, 38, 60, 22, 61, 37, 37, 20, 29, 44, 21, 40, 29, 44,
      22, 61, 37, 37, 40, 22, 61, 37, 37, 40, 0, 29, 44, 3, 3]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.StatisticalProfilingEnabled,
    #[4, 45, 44]),
  (
    IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.StatisticalProfilingEnabled__1
    , #[4, 4, 47, 48, 4, 4, 47, 44, 4, 4, 44, 4, 1, 2, 0, 5, 1, 4, 44, 1, 5, 4, 1, 3, 4, 44, 3,
      5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 4, 44, 38, 38, 2, 2, 4, 5, 1, 4, 44, 1, 5, 1, 4, 4, 47, 48,
      2, 4, 5, 4, 44, 1, 5, 4, 45, 2, 1, 5, 4, 45, 2, 1, 5, 5, 4, 45, 1, 4, 45, 1, 1, 1]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.Unreachable,
    #[4, 50, 50]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.UsingAArch32,
    #[4, 45, 2, 4, 44, 2, 0, 4, 44, 2, 0, 1, 5, 4, 52, 3, 3, 5, 4, 52, 3, 3]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.__IMPDEF_boolean,
    #[44]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.__UNKNOWN_boolean,
    #[4, 47, 48]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.undefined_Constraint,
    #[53]),
  (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.undefined_SecurityState,
    #[53])]

def walkReg : RegisterRef Regs Regs where
  get := id
  set := fun src dst => {dst with
    bank_BitVec_32 := dst.bank_BitVec_32.set .GICC_CTLR (src.bank_BitVec_32 .GICC_CTLR)
    bank_Bool := dst.bank_Bool.set .InGuardedPage (src.bank_Bool .InGuardedPage)
    bank_Int := dst.bank_Int
      |>.set .NUM_BREAKPOINTS (src.bank_Int .NUM_BREAKPOINTS)
      |>.set .NUM_WATCHPOINTS (src.bank_Int .NUM_WATCHPOINTS)
      |>.set .__num_ctx_breakpoints (src.bank_Int .__num_ctx_breakpoints)
    bank_Option_InterruptID := dst.bank_Option_InterruptID
      |>.set .__GIC_Active (src.bank_Option_InterruptID .__GIC_Active)
      |>.set .__GIC_Pending (src.bank_Option_InterruptID .__GIC_Pending) }
theorem walkReg_eq (s r : Regs) : walkReg.set r s = Footprint.restore walkWrites r s := by
  simp only [walkReg, walkWrites, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]

write_keep WalkKeep : walkReg

#prop_gen ArmFull.Functions.EDSCR_read WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto by
  wk_replay WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto
#prop_gen ArmFull.Functions.EDECCR_read WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto
    by
  wk_replay WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled WalkKeep
    IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto by
  wk_replay WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed WalkKeep
    IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto by
  wk_replay WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto

theorem stepReady_walkPatch (s : State) (r : Regs) (h : StepReady s) :
    StepReady (W walkReg r s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact CycleAddress.answers_write
      ((WalkKeep.iff _).1
       (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.EDSCR_read _)) s r edscr
  · exact CycleAddress.answers_write
      ((WalkKeep.iff _).1
       (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.EDECCR_read _)) s r
       h.off.noHalt.edeccr
  · exact CycleAddress.answers_write
      ((WalkKeep.iff _).1
       (
        IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.StatisticalProfilingEnabled
        _))
      s r h.off.speOff
  · exact CycleAddress.answers_write
      ((WalkKeep.iff _).1
       (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.BranchRecordAllowed _))
      s r h.off.brbeOff

/-- The walk may update MMIO and debug bookkeeping on an early return. The resulting state still
satisfies the incoming cycle phase. -/
theorem execReady_of_snapshot {s t : State} (phase : CycleExecReady s)
    (same : walkSnapshot t = walkSnapshot s) :
    CycleExecReady t := by
  let patch := W walkReg t.regs s
  have regEq : patch.regs = t.regs := (walkReg_eq s.regs t.regs).trans (patch_actual same)
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have next : StepReady patch := stepReady_walkPatch s t.regs step
  have ns : NonSecureCycle patch.regs := security
  exact Decode.cycleExecReady_sameRegs regEq.symm ((cycleExecReady_iff patch).2 ⟨next, ns⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.UserView.Decode.CacheWalk.stageTwo_snapshot,\
      IsaWitness.Std.UserView.Decode.CacheWalk.stageOne_snapshot" in
source_footprint_frame fullTranslate_snapshot :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) =>
    AArch64_FullTranslate va acc aligned) using walkSnapshot

theorem fullTranslate_execReady (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (s : State)
    (phase : CycleExecReady s) :
    CycleExecReady (stateOf (AArch64_FullTranslate va acc aligned s)) :=
  execReady_of_snapshot phase (fullTranslate_snapshot va acc aligned s)

/-- Every exit retains its cycle phase and avoids SEE and SError, including failures
while accessing an unbacked translation descriptor. -/
theorem fullTranslate_outcome (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (s : State) (phase : CycleExecReady s) : DecoderOutcome (AArch64_FullTranslate va acc aligned) s
        :=
      by
  have ready := fullTranslate_execReady va acc aligned s phase
  have clean := fullTranslate_noUser va acc aligned
  refine ⟨fun b t actual => clean s (.Error_SError b) t actual, ?_, ?_⟩
  · cases h : AArch64_FullTranslate va acc aligned s with
    | ok => trivial
    | error e t => cases e <;> first | trivial | exact False.elim (clean s _ t h)
  · cases h : AArch64_FullTranslate va acc aligned s with
    | ok v t => exact cycleOutcomeReady_ok_iff.2 (by simpa only [h, stateOf] using ready)
    | error e t =>
      have valid : CycleExecReady t := by simpa only [h, stateOf] using ready
      cases e <;> first | exact valid | exact False.elim (clean s _ t h)

end IsaWitness.Std.UserView.Decode.CacheWalk
end
