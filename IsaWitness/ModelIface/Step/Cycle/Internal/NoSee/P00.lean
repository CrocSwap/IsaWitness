/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CallNoSeeDisp
public import IsaWitness.ModelIface.Core.Tools.NoUserFix

/-! # No `Error_See` summaries, part 0 of 22 (D812 / decision 235) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser IsaWitness.ModelIface.Step.CallNoSee
namespace IsaWitness.ModelIface.Step.NoUserSum
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
public section
source_no_user2 ArmFull.Functions.undefined_TLBIOp :
  fun x0 x1 => undefined_TLBIOp x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_SecurityState :
  fun x0 x1 => undefined_SecurityState x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_Regime :
  fun x0 x1 => undefined_Regime x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TLBILevel :
  fun x0 x1 => undefined_TLBILevel x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TLBIMemAttr :
  fun x0 x1 => undefined_TLBIMemAttr x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_PASpace :
  fun x0 x1 => undefined_PASpace x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TLBIRecord :
  fun x0 x1 => undefined_TLBIRecord x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.IsFeatureImplemented :
  fun x0 => IsFeatureImplemented x0 allowing NotSee
source_no_user2 ArmFull.Functions.Have52BitIPAAndPASpaceExt :
  fun x0 => Have52BitIPAAndPASpaceExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.Unreachable : fun x0 => Unreachable x0 allowing NotSee
source_no_user2 ArmFull.Functions.HasLargeAddress : fun x0 => HasLargeAddress x0 allowing NotSee
source_no_user2 ArmFull.Functions.TLBIRange : fun x0 x1 => TLBIRange x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.report_tlbi : fun x0 x1 => report_tlbi x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI : fun x0 x1 => TLBI x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBI_RVAA :
  fun x0 x1 x2 x3 x4 x5 x6 => AArch64_TLBI_RVAA x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.EDSCR_read : fun x0 => EDSCR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.Halted : fun x0 => Halted x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveEL : fun x0 => HaveEL x0 allowing NotSee
source_no_user2 ArmFull.Functions.HighestEL : fun x0 => HighestEL x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveStatisticalProfilingv1p2 :
  fun x0 => HaveStatisticalProfilingv1p2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HasArchVersion : fun x0 => HasArchVersion x0 allowing NotSee
source_no_user2 ArmFull.Functions.ImpDefBool : fun x0 => ImpDefBool x0 allowing NotSee
source_no_user2 ArmFull.Functions.__IMPDEF_boolean : fun x0 => __IMPDEF_boolean x0 allowing NotSee
source_no_user2 ArmFull.Functions.__get_selected_SPMACCESSR_EL3_field :
  fun x0 => __get_selected_SPMACCESSR_EL3_field x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveSecureEL2Ext : fun x0 => HaveSecureEL2Ext x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveAArch64 : fun x0 => HaveAArch64 x0 allowing NotSee
source_no_user2 ArmFull.Functions.SCR_GEN_read : fun x0 => SCR_GEN_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsSecureBelowEL3 : fun x0 => IsSecureBelowEL3 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveAArch32EL : fun x0 => HaveAArch32EL x0 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_boolean : fun x0 => __UNKNOWN_boolean x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveVirtHostExt : fun x0 => HaveVirtHostExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.ELStateUsingAArch32K :
  fun x0 x1 => ELStateUsingAArch32K x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.ELStateUsingAArch32 :
  fun x0 x1 => ELStateUsingAArch32 x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.ELUsingAArch32 : fun x0 => ELUsingAArch32 x0 allowing NotSee
source_no_user2 ArmFull.Functions.SecureOnlyImplementation :
  fun x0 => SecureOnlyImplementation x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsSecureEL2Enabled :
  fun x0 => IsSecureEL2Enabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.EL2Enabled : fun x0 => EL2Enabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveAArch32 : fun x0 => HaveAArch32 x0 allowing NotSee
source_no_user2 ArmFull.Functions.UsingAArch32 : fun x0 => UsingAArch32 x0 allowing NotSee
source_no_user2 ArmFull.Functions.ThisInstrAddr : fun x0 => ThisInstrAddr x0 allowing NotSee
source_no_user2 ArmFull.Functions.ThisInstr : fun x0 => ThisInstr x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_Exception :
  fun x0 x1 => undefined_Exception x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_FullAddress :
  fun x0 x1 => undefined_FullAddress x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_ExceptionRecord :
  fun x0 x1 => undefined_ExceptionRecord x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_PASpace : fun x0 => __UNKNOWN_PASpace x0 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_bits : fun x0 => __UNKNOWN_bits x0 allowing NotSee
source_no_user2 ArmFull.Functions.ExceptionSyndrome : fun x0 => ExceptionSyndrome x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_CurrentCond :
  fun x0 => AArch32_CurrentCond x0 allowing NotSee
source_no_user2 ArmFull.Functions.ConditionHolds : fun x0 => ConditionHolds x0 allowing NotSee
source_no_user2 ArmFull.Functions.ConstrainUnpredictableBool :
  fun x0 => ConstrainUnpredictableBool x0 allowing NotSee
source_no_user2 ArmFull.Functions.ConditionSyndrome : fun x0 => ConditionSyndrome x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_SystemAccessTrapSyndrome :
  fun x0 x1 => AArch64_SystemAccessTrapSyndrome x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.HaveIESB : fun x0 => HaveIESB x0 allowing NotSee
source_no_user2 ArmFull.Functions.SCTLR_read : fun x0 => SCTLR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveDoubleFaultExt :
  fun x0 => HaveDoubleFaultExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveTME : fun x0 => HaveTME x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveSME : fun x0 => HaveSME x0 allowing NotSee
source_no_user2 ArmFull.Functions.ThisInstrLength : fun x0 => ThisInstrLength x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_ExceptionClass :
  fun x0 x1 => AArch64_ExceptionClass x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.ESR_set : fun x0 x1 => ESR_set x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.HaveRME : fun x0 => HaveRME x0 allowing NotSee
source_no_user2 ArmFull.Functions.HavePFAR : fun x0 => HavePFAR x0 allowing NotSee
source_no_user2 ArmFull.Functions.PFAR_set : fun x0 x1 => PFAR_set x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.HaveSecureState : fun x0 => HaveSecureState x0 allowing NotSee
source_no_user2 ArmFull.Functions.EffectiveSCR_EL3_NS :
  fun x0 => EffectiveSCR_EL3_NS x0 allowing NotSee
source_no_user2 ArmFull.Functions.SecurityStateAtEL : fun x0 => SecurityStateAtEL x0 allowing NotSee
source_no_user2 ArmFull.Functions.CurrentSecurityState :
  fun x0 => CurrentSecurityState x0 allowing NotSee
source_no_user2 ArmFull.Functions.FAR_set : fun x0 x1 => FAR_set x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_ReportException :
  fun x0 x1 => AArch64_ReportException x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.HaveGCS : fun x0 => HaveGCS x0 allowing NotSee
source_no_user2 ArmFull.Functions.SPSR_svc_read : fun x0 => SPSR_svc_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.SPSR_svc_write : fun x0 => SPSR_svc_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.SPSR_hyp_read : fun x0 => SPSR_hyp_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.SPSR_hyp_write : fun x0 => SPSR_hyp_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.ELR_set : fun x0 x1 => ELR_set x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.ELR_set__1 : fun x0 => ELR_set__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HavePANExt : fun x0 => HavePANExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.ELIsInHost : fun x0 => ELIsInHost x0 allowing NotSee
source_no_user2 ArmFull.Functions.S1TranslationRegime :
  fun x0 => S1TranslationRegime x0 allowing NotSee
source_no_user2 ArmFull.Functions.S1TranslationRegime__1 :
  fun x0 => S1TranslationRegime__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.SCTLR_read__1 : fun x0 => SCTLR_read__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveUAOExt : fun x0 => HaveUAOExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveBTIExt : fun x0 => HaveBTIExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveSSBSExt : fun x0 => HaveSSBSExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveMTEExt : fun x0 => HaveMTEExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.EDSCR_write : fun x0 => EDSCR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.ExternalInvasiveDebugEnabled :
  fun x0 => ExternalInvasiveDebugEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.ExternalRealmInvasiveDebugEnabled :
  fun x0 => ExternalRealmInvasiveDebugEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.ExternalSecureInvasiveDebugEnabled :
  fun x0 => ExternalSecureInvasiveDebugEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.ExternalRootInvasiveDebugEnabled :
  fun x0 => ExternalRootInvasiveDebugEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_bit : fun x0 => __UNKNOWN_bit x0 allowing NotSee
source_no_user2 ArmFull.Functions.UpdateEDSCRFields : fun x0 => UpdateEDSCRFields x0 allowing NotSee
source_no_user2 ArmFull.Functions.EndOfInstruction : fun x0 => EndOfInstruction x0 allowing NotSee
source_no_user2 ArmFull.Functions.ResetSVEState : fun x0 => ResetSVEState x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsInHost : fun x0 => IsInHost x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsSMEEnabled : fun x0 => IsSMEEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveSVE : fun x0 => HaveSVE x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsOriginalSVEEnabled :
  fun x0 => IsOriginalSVEEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsSVEEnabled : fun x0 => IsSVEEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_IsFPEnabled :
  fun x0 => AArch64_IsFPEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.HCPTR_read : fun x0 => HCPTR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.CPACR_read__1 : fun x0 => CPACR_read__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_IsFPEnabled :
  fun x0 => AArch32_IsFPEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsFPEnabled : fun x0 => IsFPEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.MaxImplementedSVL : fun x0 => MaxImplementedSVL x0 allowing NotSee
source_no_user2 ArmFull.Functions.FloorPow2 : fun x0 => FloorPow2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.CeilPow2 : fun x0 => CeilPow2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsPow2 : fun x0 => IsPow2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.ImplementedSMEVectorLength :
  fun x0 => ImplementedSMEVectorLength x0 allowing NotSee
source_no_user2 ArmFull.Functions.__ArmCertRequireVectorLength :
  fun x0 => __ArmCertRequireVectorLength x0 allowing NotSee
source_no_user2 ArmFull.Functions.CurrentSVL_read : fun x0 => CurrentSVL_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.MaxImplementedVL : fun x0 => MaxImplementedVL x0 allowing NotSee
source_no_user2 ArmFull.Functions.ImplementedSVEVectorLength :
  fun x0 => ImplementedSVEVectorLength x0 allowing NotSee
source_no_user2 ArmFull.Functions.CurrentNSVL_read : fun x0 => CurrentNSVL_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.CurrentVL_read : fun x0 => CurrentVL_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.MaybeZeroSVEUppers :
  fun x0 => MaybeZeroSVEUppers x0 allowing NotSee
source_no_user2 ArmFull.Functions.write_gpr_bits :
  fun x0 x1 x2 x3 => write_gpr_bits x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.set_R_bits :
  fun x0 x1 x2 x3 => set_R_bits x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_MaybeZeroRegisterUppers :
  fun x0 => AArch64_MaybeZeroRegisterUppers x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TMFailure :
  fun x0 x1 => undefined_TMFailure x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.HaveBRBExt : fun x0 => HaveBRBExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveBRBEv1p1 : fun x0 => HaveBRBEv1p1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.BranchRecordAllowed :
  fun x0 => BranchRecordAllowed x0 allowing NotSee
source_no_user2 ArmFull.Functions.write_gpr : fun x0 x1 => write_gpr x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.set_R : fun x0 x1 => set_R x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.X_set : fun x0 x1 x2 => X_set x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.Hint_Branch : fun x0 => Hint_Branch x0 allowing NotSee
source_no_user2 ArmFull.Functions.HavePACExt : fun x0 => HavePACExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.EffectiveTBI :
  fun x0 x1 x2 => EffectiveTBI x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AddrTop : fun x0 x1 x2 => AddrTop x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_BranchAddr :
  fun x0 x1 => AArch64_BranchAddr x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.HaveStatisticalProfiling :
  fun x0 => HaveStatisticalProfiling x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveECVExt : fun x0 => HaveECVExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveMTEAsymFaultExt :
  fun x0 => HaveMTEAsymFaultExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.C27bSimpleAllowed :
  fun x0 x1 => C27bSimpleAllowed x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.C27bSelect : fun x0 => C27bSelect x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_Constraint :
  fun x0 x1 => undefined_Constraint x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.ConstrainUnpredictableBits :
  fun x0 x1 => ConstrainUnpredictableBits x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.ProfilingBufferOwner :
  fun x0 => ProfilingBufferOwner x0 allowing NotSee
source_no_user2 ArmFull.Functions.ProfilingBufferEnabled :
  fun x0 => ProfilingBufferEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.StatisticalProfilingEnabled__1 :
  fun x0 => StatisticalProfilingEnabled__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.StatisticalProfilingEnabled :
  fun x0 => StatisticalProfilingEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.FilterBranchRecord :
  fun x0 x1 => FilterBranchRecord x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.BranchRawCycleCount :
  fun x0 => BranchRawCycleCount x0 allowing NotSee
source_no_user2 ArmFull.Functions.BRBCycleCountingEnabled :
  fun x0 => BRBCycleCountingEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.FirstBranchAfterProhibited :
  fun x0 => FirstBranchAfterProhibited x0 allowing NotSee
source_no_user2 ArmFull.Functions.BranchEncCycleCount :
  fun x0 => BranchEncCycleCount x0 allowing NotSee
source_no_user2 ArmFull.Functions.BRBEMispredictAllowed :
  fun x0 => BRBEMispredictAllowed x0 allowing NotSee
source_no_user2 ArmFull.Functions.PC_read : fun x0 => PC_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.Havev8p9Debug : fun x0 => Havev8p9Debug x0 allowing NotSee
end
end IsaWitness.ModelIface.Step.NoUserSum
