/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
public import IsaWitness.Std.Forms.Branch.BTI
public import IsaWitness.Std.Forms.System.PacHint
public import IsaWitness.Std.Forms.System.Hint
public import IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Forms.Internal.Retry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.Forms.Branch.BTI
import all IsaWitness.Std.Forms.System.PacHint
import all IsaWitness.Std.Forms.System.Hint
import all IsaWitness.Std.Forms.System.Immediate

public section

/-! Actual `ExecuteA64` SEE-retry proofs for the 5 non-SIMD SEE-retry-capable release roots:
`BTI`, `AutiaHint`, `AutibHint`, `Hint`, and `MsrImm`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- `A64EL0OK` version of `decodeExecute_result_of_retry`: yields both `KeepsBtt` (unconditionally)
and `ResultOK` (given `NoME`) across an `ExecuteA64` SEE retry. -/
theorem decodeExecute_a64EL0_of_retry {real : Type} [SailReal real]
    (word : BitVec 32) (s : State) (off : Debug.Off s)
    (first : A64EL0OK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s))
    (retry : ∀ error t,
      (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s =
        .error (.User error) t → IsSEE error = true →
      haltedAt t.regs = false ∧
        A64EL0OK ((__DecodeA64 (real := real) (BitVec.toNat t.regs._PC) word : SailM Unit) t)) :
    A64EL0OK ((__DecodeExecute (real := real) .__A64 word : SailM Unit) s) := by
  rw [decodeExecuteA64 real word s (haltedAt_of_off off)]
  unfold decodeRun
  let runFirst : SailM Unit := do
    let pc ← readReg Register._PC
    __DecodeA64 (real := real) (BitVec.toNat pc) word
  let handler : exception → SailM Unit := fun e =>
    if IsSEE e then ExecuteA64 (real := real) word else sailThrow e
  change A64EL0OK (sailTryCatch runFirst handler s)
  have routed : runFirst s = (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s := rfl
  rw [← routed] at first retry
  cases outcome : runFirst s with
  | ok a t =>
    have core : runFirst s = (pure a : SailM Unit) t := outcome
    rw [tryCatchAtResult handler core]
    rw [outcome] at first
    exact first
  | error e t =>
    cases e with
    | User e =>
      have core : runFirst s = (sailThrow e : SailM Unit) t := outcome
      rw [tryCatchAtResult handler core]
      change A64EL0OK (handler e t)
      cases see : IsSEE e with
      | false =>
        rw [outcome] at first
        simp only [handler, see, Bool.false_eq_true, ↓reduceIte]
        exact first
      | true =>
        obtain ⟨running, kept⟩ := retry e t outcome see
        simpa only [handler, see, Bool.true_eq, ↓reduceIte, executeA64_whenNotHalted word t running] using kept
    | _ =>
      have core : runFirst s = (EStateM.throw _ : SailM Unit) t := outcome
      rw [tryCatchAtResult handler core]
      rw [outcome] at first
      exact first

/-- Unconditional `KeepsBtt` from `A64EL0OK`. -/
theorem keepsBtt_of_a64EL0OK {α : Type} {m : SailM α} {s : State} (h : A64EL0OK (m s)) :
    KeepsBtt m s := by
  intro _
  cases o : m s with
  | ok _ _ => rw [o] at h; simpa only [o, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] using h.1.2
  | error e _ =>
    rw [o] at h
    cases e <;> (first
      | exact h.2
      | exact h)

/-- `ResultOK` from `A64EL0OK` and `NoME`. -/
theorem resultOK_of_a64EL0OK {α : Type} {m : SailM α} {s : State}
    (h : A64EL0OK (m s)) (noME : NoME m s) : ResultOK (m s) := by
  cases o : m s with
  | ok _ _ => rw [o] at h; simpa only [ResultOK] using h.1
  | error e t =>
    obtain ⟨u, rfl⟩ := (noME_iff.1 noME) e t o
    rw [o] at h
    exact ⟨h.1.imp id (congrArg Error.User), h.2⟩

theorem KAAuto.ArmFull.Functions.TrapPACUse (target_el : BitVec 2) :
    KeepsA64EL0 (_root_.ArmFull.Functions.TrapPACUse target_el) := by
  unfold _root_.ArmFull.Functions.TrapPACUse; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.S1TranslationRegime (el : BitVec 2) :
    KeepsA64EL0 (_root_.ArmFull.Functions.S1TranslationRegime el) := by
  unfold _root_.ArmFull.Functions.S1TranslationRegime; ka_steps_no_unfold

open Lean Elab Command in
elab "#ka_seeretries_pac" : command => do
  let script ← `(Parser.Tactic.tacticSeq| repeat' (first | ka_step_no_unfold | split))
  let names : Array Name := #[
    `ArmFull.Functions.HaveAArch32EL,
    `ArmFull.Functions.HaveAArch64,
    `ArmFull.Functions.HaveSecureEL2Ext,
    `ArmFull.Functions.HaveVirtHostExt,
    `ArmFull.Functions.__UNKNOWN_boolean,
    `ArmFull.Functions.ELStateUsingAArch32K,
    `ArmFull.Functions.ELStateUsingAArch32,
    `ArmFull.Functions.SCR_GEN_read,
    `ArmFull.Functions.AArch64_PACFailException,
    `ArmFull.Functions.AArch64_HaveHPDExt,
    `ArmFull.Functions.AArch64_HaveS1TG,
    `ArmFull.Functions.PhysicalCountInt,
    `ArmFull.Functions.ImpDefBits,
    `ArmFull.Functions.__IMPDEF_bits,
    `ArmFull.Functions.undefined_TGx,
    `ArmFull.Functions.AArch64_S1DecodeTG0,
    `ArmFull.Functions.AArch64_S1DecodeTG1,
    `ArmFull.Functions.C47PickALUEXCEPTIONRETURN,
    `ArmFull.Functions.C47PickBASEOVERLAP,
    `ArmFull.Functions.C47PickBPNOTCTXCMP,
    `ArmFull.Functions.C47PickBPNOTIMPL,
    `ArmFull.Functions.C47PickDATAOVERLAP,
    `ArmFull.Functions.C47PickDEVICETAGSTORE,
    `ArmFull.Functions.C47PickDEVPAGE2,
    `ArmFull.Functions.C47PickINSTRDEVICE,
    `ArmFull.Functions.C47PickLDPOVERLAP,
    `ArmFull.Functions.C47PickLS64UNSUPPORTED,
    `ArmFull.Functions.C47PickMOPSOVERLAP31,
    `ArmFull.Functions.C47PickNVNV1,
    `ArmFull.Functions.C47PickRESBPMASK,
    `ArmFull.Functions.C47PickRESTnSZ,
    `ArmFull.Functions.C47PickRESWPMASK,
    `ArmFull.Functions.C47PickS2RESMEMATTR,
    `ArmFull.Functions.C47PickSMD,
    `ArmFull.Functions.C47PickShareability,
    `ArmFull.Functions.C47PickVMSR,
    `ArmFull.Functions.C47PickWBOVERLAPLD,
    `ArmFull.Functions.C47PickWBOVERLAPST,
    `ArmFull.Functions.ConstrainUnpredictable,
    `ArmFull.Functions.Have128BitDescriptorExt,
    `ArmFull.Functions.Have52BitIPAAndPASpaceExt,
    `ArmFull.Functions.HaveAIEExt,
    `ArmFull.Functions.HaveAccessFlagUpdateExt,
    `ArmFull.Functions.HaveAccessFlagUpdateForTableExt,
    `ArmFull.Functions.HaveDirtyBitModifierExt,
    `ArmFull.Functions.HaveE0PDExt,
    `ArmFull.Functions.HaveFeatCMOW,
    `ArmFull.Functions.HaveFeatMEC,
    `ArmFull.Functions.HaveMTE2Ext,
    `ArmFull.Functions.HaveMTE4Ext,
    `ArmFull.Functions.HavePACExt,
    `ArmFull.Functions.HavePAN3Ext,
    `ArmFull.Functions.HaveS1PIExt,
    `ArmFull.Functions.HaveSVE,
    `ArmFull.Functions.HaveTHExt,
    `ArmFull.Functions.HaveTME,
    `ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt,
    `ArmFull.Functions.HaveFeatSCTLR2,
    `ArmFull.Functions.IsSCTLR2EL2Enabled,
    `ArmFull.Functions.HaveFeatTCR2,
    `ArmFull.Functions.HaveFeatHCX,
    `ArmFull.Functions.IsHCRXEL2Enabled,
    `ArmFull.Functions.IsTCR2EL1Enabled,
    `ArmFull.Functions.undefined_TTBR0_Type,
    `ArmFull.Functions.TTBR0_read,
    `ArmFull.Functions.TTBR0_EL1_read,
    `ArmFull.Functions.undefined_TTBR1_Type,
    `ArmFull.Functions.TTBR1_read,
    `ArmFull.Functions.TTBR1_EL1_read,
    `ArmFull.Functions.undefined_MAIRType,
    `ArmFull.Functions.undefined_S1PIRType,
    `ArmFull.Functions.undefined_S1TTWParams,
    `ArmFull.Functions.AArch64_S1TTWParamsEL10,
    `ArmFull.Functions.IsTCR2EL2Enabled,
    `ArmFull.Functions.AArch64_S1TTWParamsEL2,
    `ArmFull.Functions.TTBR0_EL2_read,
    `ArmFull.Functions.AArch64_S1TTWParamsEL20,
    `ArmFull.Functions.AArch64_S1TTWParamsEL3,
    `ArmFull.Functions.AArch64_GetS1TTWParams,
    `ArmFull.Functions.HaveSmallTranslationTableExt,
    `ArmFull.Functions.AArch64_MaxTxSZ,
    `ArmFull.Functions.Have52BitVAExt,
    `ArmFull.Functions.Have56BitVAExt,
    `ArmFull.Functions.AArch64_S1MinTxSZ,
    `ArmFull.Functions.AArch64_S1TxSZFaults,
    `ArmFull.Functions.AArch64_PACEffectiveTxSZ,
    `ArmFull.Functions.Unreachable,
    `ArmFull.Functions.undefined_Regime,
    `ArmFull.Functions.TranslationRegime,
    `ArmFull.Functions.CalculateBottomPACBit,
    `ArmFull.Functions.__UNKNOWN_bits,
    `ArmFull.Functions.ComputePACIMPDEF,
    `ArmFull.Functions.PACCellInvShuffle,
    `ArmFull.Functions.PACCellShuffle,
    `ArmFull.Functions.PACInvSub,
    `ArmFull.Functions.RotCell,
    `ArmFull.Functions.PACMult,
    `ArmFull.Functions.PACSub,
    `ArmFull.Functions.PACSub1,
    `ArmFull.Functions.TweakCellInvRot,
    `ArmFull.Functions.TweakInvShuffle,
    `ArmFull.Functions.TweakCellRot,
    `ArmFull.Functions.TweakShuffle,
    `ArmFull.Functions.ComputePACQARMA,
    `ArmFull.Functions.HavePACIMPAuth,
    `ArmFull.Functions.HavePACIMPGeneric,
    `ArmFull.Functions.UsePACIMP,
    `ArmFull.Functions.HavePACQARMA3Auth,
    `ArmFull.Functions.HavePACQARMA3Generic,
    `ArmFull.Functions.UsePACQARMA3,
    `ArmFull.Functions.HavePACQARMA5Auth,
    `ArmFull.Functions.HavePACQARMA5Generic,
    `ArmFull.Functions.UsePACQARMA5,
    `ArmFull.Functions.ComputePAC,
    `ArmFull.Functions.EffectiveMTX,
    `ArmFull.Functions.EffectiveTBI,
    `ArmFull.Functions.HaveEnhancedPAC2,
    `ArmFull.Functions.HaveFPAC,
    `ArmFull.Functions.HaveFPACCombined,
    `ArmFull.Functions.Auth,
    `ArmFull.Functions.HasArchVersion,
    `ArmFull.Functions.HaveStatisticalProfilingv1p2,
    `ArmFull.Functions.HighestEL,
    `ArmFull.Functions.ImpDefBool,
    `ArmFull.Functions.__IMPDEF_boolean,
    `ArmFull.Functions.IsSecureBelowEL3,
    `ArmFull.Functions.ELUsingAArch32,
    `ArmFull.Functions.S1TranslationRegime,
    `ArmFull.Functions.S1TranslationRegime__1,
    `ArmFull.Functions.HaveFlagFormatExt,
    `ArmFull.Functions.execute_aarch64_instrs_integer_flags_xaflag,
    `ArmFull.Functions.decode_xaflag_aarch64_instrs_integer_flags_xaflag,
    `ArmFull.Functions.SCTLR_read__1,
    `ArmFull.Functions.BTypeCompatible_PACIXSP,
    `ArmFull.Functions.SetBTypeCompatible,
    `ArmFull.Functions.SP_read,
    `ArmFull.Functions.Strip,
    `ArmFull.Functions.ConstPACField,
    `ArmFull.Functions.HaveEnhancedPAC,
    `ArmFull.Functions.PtrHasUpperAndLowerAddRanges,
    `ArmFull.Functions.AddPAC,
    `ArmFull.Functions.AddPACIA,
    `ArmFull.Functions.AddPACIB,
    `ArmFull.Functions.execute_aarch64_instrs_integer_pac_strip_dp_1src,
    `ArmFull.Functions.execute_aarch64_instrs_integer_pac_pacia_dp_1src,
    `ArmFull.Functions.execute_aarch64_instrs_integer_pac_pacib_dp_1src,
    `ArmFull.Functions.decode_xpac_aarch64_instrs_integer_pac_strip_hint,
    `ArmFull.Functions.decode_pacia_aarch64_instrs_integer_pac_pacia_hint,
    `ArmFull.Functions.decode_pacib_aarch64_instrs_integer_pac_pacib_hint,
    `ArmFull.Functions.AddrTop,
    `ArmFull.Functions.HaveAArch32,
    `ArmFull.Functions.UsingAArch32,
    `ArmFull.Functions.AArch64_BranchAddr,
    `ArmFull.Functions.HaveBRBExt,
    `ArmFull.Functions.HaveStatisticalProfiling,
    `ArmFull.Functions.C27bSelect,
    `ArmFull.Functions.HaveECVExt,
    `ArmFull.Functions.HaveMTEAsymFaultExt,
    `ArmFull.Functions.C27bSimpleAllowed,
    `ArmFull.Functions.undefined_Constraint,
    `ArmFull.Functions.ConstrainUnpredictableBits,
    `ArmFull.Functions.SecureOnlyImplementation,
    `ArmFull.Functions.undefined_SecurityState,
    `ArmFull.Functions.ProfilingBufferOwner,
    `ArmFull.Functions.ProfilingBufferEnabled,
    `ArmFull.Functions.SecurityStateAtEL,
    `ArmFull.Functions.StatisticalProfilingEnabled__1,
    `ArmFull.Functions.StatisticalProfilingEnabled,
    `ArmFull.Functions.SPEBranch__1,
    `ArmFull.Functions.SPEBranch,
    `ArmFull.Functions.BRBEMispredictAllowed,
    `ArmFull.Functions.BRBCycleCountingEnabled,
    `ArmFull.Functions.BranchRawCycleCount,
    `ArmFull.Functions.FirstBranchAfterProhibited,
    `ArmFull.Functions.BranchEncCycleCount,
    `ArmFull.Functions.HaveBRBEv1p1,
    `ArmFull.Functions.BranchRecordAllowed,
    `ArmFull.Functions.FilterBranchRecord,
    `ArmFull.Functions.PC_read,
    `ArmFull.Functions.Havev8p9Debug,
    `ArmFull.Functions.C27cEnsureDebugConfig,
    `ArmFull.Functions.getNumBreakpoints,
    `ArmFull.Functions.getNumCtxBreakpoints,
    `ArmFull.Functions.getNumWatchpoints,
    `ArmFull.Functions.ImpDefInt,
    `ArmFull.Functions.__IMPDEF_integer,
    `ArmFull.Functions.GetNumEventCounters,
    `ArmFull.Functions.HavePMUv3ICNTR,
    `ArmFull.Functions.ExternalInvasiveDebugEnabled,
    `ArmFull.Functions.HaveNoninvasiveDebugAuth,
    `ArmFull.Functions.ExternalNoninvasiveDebugEnabled,
    `ArmFull.Functions.ExternalSecureInvasiveDebugEnabled,
    `ArmFull.Functions.ExternalSecureNoninvasiveDebugEnabled,
    `ArmFull.Functions.HDCR_read,
    `ArmFull.Functions.HaveHPMDExt,
    `ArmFull.Functions.HaveNoSecurePMUDisableOverride,
    `ArmFull.Functions.HavePMUv3p5,
    `ArmFull.Functions.HavePMUv3p7,
    `ArmFull.Functions.PMCNTENCLR_read,
    `ArmFull.Functions.PMCR_read,
    `ArmFull.Functions.PMINTENCLR_read,
    `ArmFull.Functions.PMOVSR_read,
    `ArmFull.Functions.ConstrainUnpredictableBool,
    `ArmFull.Functions.HaveFeatHPMN0,
    `ArmFull.Functions.PMUCounterIsHyp,
    `ArmFull.Functions.PMUOverflowCondition,
    `ArmFull.Functions.HiLoPMUOverflow,
    `ArmFull.Functions.PMCCFILTR_read,
    `ArmFull.Functions.PMCNTENSET_read,
    `ArmFull.Functions.PMEVTYPER_read,
    `ArmFull.Functions.SDER32_EL3_read,
    `ArmFull.Functions.SDER_read,
    `ArmFull.Functions.CountPMUEvents,
    `ArmFull.Functions.IncrementInstructionCounter,
    `ArmFull.Functions.HavePMUv3,
    `ArmFull.Functions.PMUEvent__2,
    `ArmFull.Functions.HaveStatisticalProfilingv1p1,
    `ArmFull.Functions.HaveStatisticalProfilingv1p4,
    `ArmFull.Functions.SPEEvent,
    `ArmFull.Functions.PMUEvent__1,
    `ArmFull.Functions.PMUEvent,
    `ArmFull.Functions.GetBRBENumRecords,
    `ArmFull.Functions.UpdateBranchRecordBuffer,
    `ArmFull.Functions.BRBEBranch
  ]
  propGenNames "SeeRetryPac" names (mkIdent `IsaWitness.Std.UserView.Decode.KeepsA64EL0)
    (mkIdent `IsaWitness.Std.UserView.Decode.KAAuto) script

#ka_seeretries_pac

theorem ka_branchTo {n : Nat} (target : BitVec n) (branch_type : BranchType)
    (branch_conditional : Bool) (hbt : branch_type ≠ BranchType.BranchType_RESET) :
    KeepsA64EL0 (_root_.ArmFull.Functions.BranchTo (k_N := n) target branch_type branch_conditional) := by
  unfold _root_.ArmFull.Functions.BranchTo
  repeat' (first
    | (ev_head ArmFull.Functions.Hint_Branch; exact ka_hint _ hbt)
    | ka_step_no_unfold
    | split)

open Lean Elab Command in
elab "#ka_seeretries_msr" : command => do
  let script ← `(Parser.Tactic.tacticSeq| repeat' (first
    | (ev_head ArmFull.Functions.BranchTo; apply ka_branchTo; intro h; cases h)
    | ka_step_no_unfold
    | split))
  let names : Array Name := #[
    `ArmFull.Functions.CheckTransactionalSystemAccess,
    `ArmFull.Functions.EndOfInstruction,
    `ArmFull.Functions.FloorPow2,
    `ArmFull.Functions.CeilPow2,
    `ArmFull.Functions.IsPow2,
    `ArmFull.Functions.MaxImplementedVL,
    `ArmFull.Functions.ImplementedSVEVectorLength,
    `ArmFull.Functions.__ArmCertRequireVectorLength,
    `ArmFull.Functions.CurrentNSVL_read,
    `ArmFull.Functions.MaxImplementedSVL,
    `ArmFull.Functions.ImplementedSMEVectorLength,
    `ArmFull.Functions.CurrentSVL_read,
    `ArmFull.Functions.CurrentVL_read,
    `ArmFull.Functions.FFR_set,
    `ArmFull.Functions.HaveGCS,
    `ArmFull.Functions.AArch64_IsFPEnabled,
    `ArmFull.Functions.CPACR_read__1,
    `ArmFull.Functions.HCPTR_read,
    `ArmFull.Functions.AArch32_IsFPEnabled,
    `ArmFull.Functions.IsFPEnabled,
    `ArmFull.Functions.IsOriginalSVEEnabled,
    `ArmFull.Functions.IsSMEEnabled,
    `ArmFull.Functions.IsSVEEnabled,
    `ArmFull.Functions.P_set,
    `ArmFull.Functions.SP_set,
    `ArmFull.Functions.V_set,
    `ArmFull.Functions.Z_set,
    `ArmFull.Functions.RestoreTransactionCheckpointParameterised,
    `ArmFull.Functions.RestoreTransactionCheckpoint,
    `ArmFull.Functions.FailTransaction__1,
    `ArmFull.Functions.FailTransaction,
    `ArmFull.Functions.AArch64_CheckSystemAccess,
    `ArmFull.Functions.CheckSMEAccess,
    `ArmFull.Functions.ResetSVEState,
    `ArmFull.Functions.SetPSTATE_SM,
    `ArmFull.Functions.ResetSMEState,
    `ArmFull.Functions.SetPSTATE_ZA,
    `ArmFull.Functions.execute_aarch64_instrs_system_register_cpsr,
    `ArmFull.Functions.HaveDITExt,
    `ArmFull.Functions.HaveFeatEBEP,
    `ArmFull.Functions.HaveFeatNMI,
    `ArmFull.Functions.HaveMTEExt,
    `ArmFull.Functions.HavePANExt,
    `ArmFull.Functions.HaveSSBSExt,
    `ArmFull.Functions.HaveUAOExt,
    `ArmFull.Functions.undefined_PSTATEField,
    `ArmFull.Functions.decode_msr_imm_aarch64_instrs_system_register_cpsr
  ]
  propGenNames "SeeRetryMsr" names (mkIdent `IsaWitness.Std.UserView.Decode.KeepsA64EL0)
    (mkIdent `IsaWitness.Std.UserView.Decode.KAAuto) script

#ka_seeretries_msr


end IsaWitness.Std.UserView.Decode
end
