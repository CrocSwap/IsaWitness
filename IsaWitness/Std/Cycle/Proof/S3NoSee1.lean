module
public import IsaWitness.Std.Cycle.Proof.S3CallNoSeeDisp
public import IsaWitness.Std.Cycle.Proof.S3NoSee0

/-! # No `Error_See` summaries, part 1 of 22 (decision 235)

`∀ args, NoUserBut NotSee (F args)` for model functions in the call closure of the `ModelCallsNoSee` roots,
leaf-first, each as `IsaWitness.Std.Cycle.Proof.NoUserSum.<F>` (the `S3NoUserFix` registry). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser IsaWitness.Std.Cycle.Proof.CallNoSee
namespace IsaWitness.Std.Cycle.Proof.NoUserSum
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
public section
source_no_user2 ArmFull.Functions.C27cEnsureDebugConfig : fun x0 => C27cEnsureDebugConfig x0 allowing NotSee
source_no_user2 ArmFull.Functions.getNumBreakpoints : fun x0 => getNumBreakpoints x0 allowing NotSee
source_no_user2 ArmFull.Functions.getNumWatchpoints : fun x0 => getNumWatchpoints x0 allowing NotSee
source_no_user2 ArmFull.Functions.getNumCtxBreakpoints : fun x0 => getNumCtxBreakpoints x0 allowing NotSee
source_no_user2 ArmFull.Functions.ImpDefInt : fun x0 => ImpDefInt x0 allowing NotSee
source_no_user2 ArmFull.Functions.__IMPDEF_integer : fun x0 => __IMPDEF_integer x0 allowing NotSee
source_no_user2 ArmFull.Functions.GetBRBENumRecords : fun x0 => GetBRBENumRecords x0 allowing NotSee
source_no_user2 ArmFull.Functions.UpdateBranchRecordBuffer : fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => UpdateBranchRecordBuffer x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 allowing NotSee
source_no_user2 ArmFull.Functions.GetNumEventCounters : fun x0 => GetNumEventCounters x0 allowing NotSee
source_no_user2 ArmFull.Functions.HavePMUv3ICNTR : fun x0 => HavePMUv3ICNTR x0 allowing NotSee
source_no_user2 ArmFull.Functions.HDCR_read : fun x0 => HDCR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatHPMN0 : fun x0 => HaveFeatHPMN0 x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMUCounterIsHyp : fun x0 => PMUCounterIsHyp x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMCR_read : fun x0 => PMCR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMCNTENSET_read : fun x0 => PMCNTENSET_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.HavePMUv3p7 : fun x0 => HavePMUv3p7 x0 allowing NotSee
source_no_user2 ArmFull.Functions.SDER32_EL3_read : fun x0 => SDER32_EL3_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.SDER_read : fun x0 => SDER_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveHPMDExt : fun x0 => HaveHPMDExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveNoSecurePMUDisableOverride : fun x0 => HaveNoSecurePMUDisableOverride x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveNoninvasiveDebugAuth : fun x0 => HaveNoninvasiveDebugAuth x0 allowing NotSee
source_no_user2 ArmFull.Functions.ExternalNoninvasiveDebugEnabled : fun x0 => ExternalNoninvasiveDebugEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.ExternalSecureNoninvasiveDebugEnabled : fun x0 => ExternalSecureNoninvasiveDebugEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMOVSR_read : fun x0 => PMOVSR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMCNTENCLR_read : fun x0 => PMCNTENCLR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMINTENCLR_read : fun x0 => PMINTENCLR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMUOverflowCondition : fun x0 x1 x2 x3 x4 x5 x6 => PMUOverflowCondition x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.HiLoPMUOverflow : fun x0 => HiLoPMUOverflow x0 allowing NotSee
source_no_user2 ArmFull.Functions.HavePMUv3p5 : fun x0 => HavePMUv3p5 x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMCCFILTR_read : fun x0 => PMCCFILTR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMEVTYPER_read : fun x0 => PMEVTYPER_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.CountPMUEvents : fun x0 => CountPMUEvents x0 allowing NotSee
source_no_user2 ArmFull.Functions.IncrementInstructionCounter : fun x0 => IncrementInstructionCounter x0 allowing NotSee
source_no_user2 ArmFull.Functions.HavePMUv3 : fun x0 => HavePMUv3 x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMUEvent__2 : fun x0 x1 x2 => PMUEvent__2 x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.HaveStatisticalProfilingv1p4 : fun x0 => HaveStatisticalProfilingv1p4 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveStatisticalProfilingv1p1 : fun x0 => HaveStatisticalProfilingv1p1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.SPEEvent : fun x0 => SPEEvent x0 allowing NotSee
source_no_user2 ArmFull.Functions.PMUEvent__1 : fun x0 x1 => PMUEvent__1 x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.PMUEvent : fun x0 => PMUEvent x0 allowing NotSee
source_no_user2 ArmFull.Functions.BRBEBranch : fun x0 x1 x2 => BRBEBranch x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.SP_set : fun x0 => SP_set x0 allowing NotSee
source_no_user2 ArmFull.Functions.Z_set : fun x0 x1 x2 => Z_set x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.P_set : fun x0 x1 x2 => P_set x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.FFR_set : fun x0 x1 => FFR_set x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.V_set : fun x0 x1 x2 => V_set x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.RestoreTransactionCheckpointParameterised : fun x0 x1 => RestoreTransactionCheckpointParameterised x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.RestoreTransactionCheckpoint : fun x0 => RestoreTransactionCheckpoint x0 allowing NotSee
source_no_user2 ArmFull.Functions.FailTransaction__1 : fun x0 x1 x2 x3 => FailTransaction__1 x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.FailTransaction : fun x0 x1 => FailTransaction x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TakeExceptionInDebugState : fun x0 x1 => AArch64_TakeExceptionInDebugState x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.InsertIESBBeforeException : fun x0 => InsertIESBBeforeException x0 allowing NotSee
source_no_user2 ArmFull.Functions.__GIC_InterruptPending : fun x0 => __GIC_InterruptPending x0 allowing NotSee
source_no_user2 ArmFull.Functions.IRQPending : fun x0 => IRQPending x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatNMI : fun x0 => HaveFeatNMI x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_PendingUnmaskedPhysicalInterrupts : fun x0 => AArch64_PendingUnmaskedPhysicalInterrupts x0 allowing NotSee
source_no_user2 ArmFull.Functions.HCR_read : fun x0 => HCR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.EffectiveEA : fun x0 => EffectiveEA x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_PendingUnmaskedPhysicalInterrupts : fun x0 => AArch32_PendingUnmaskedPhysicalInterrupts x0 allowing NotSee
source_no_user2 ArmFull.Functions.ThrowSError : fun x0 => ThrowSError x0 allowing NotSee
source_no_user2 ArmFull.Functions.TakeUnmaskedPhysicalSErrorInterrupts : fun x0 => TakeUnmaskedPhysicalSErrorInterrupts x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveDITExt : fun x0 => HaveDITExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.GetPSRFromPSTATE : fun x0 x1 => GetPSRFromPSTATE x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.HaveNV2Ext : fun x0 => HaveNV2Ext x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveNVExt : fun x0 => HaveNVExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.VBAR_read : fun x0 => VBAR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.VBAR_read__1 : fun x0 => VBAR_read__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveDoubleLock : fun x0 => HaveDoubleLock x0 allowing NotSee
source_no_user2 ArmFull.Functions.DBGOSDLR_read : fun x0 => DBGOSDLR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.DBGPRCR_read : fun x0 => DBGPRCR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.DoubleLockStatus : fun x0 => DoubleLockStatus x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaltingAllowed : fun x0 => HaltingAllowed x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveExtendedECDebugEvents : fun x0 => HaveExtendedECDebugEvents x0 allowing NotSee
source_no_user2 ArmFull.Functions.EDECCR_read : fun x0 => EDECCR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.Havev8p8Debug : fun x0 => Havev8p8Debug x0 allowing NotSee
source_no_user2 ArmFull.Functions.DLR_write : fun x0 => DLR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.DSPSR_write : fun x0 => DSPSR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.DSPSR2_write : fun x0 => DSPSR2_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.Halt__1 : fun x0 x1 => Halt__1 x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.Halt : fun x0 => Halt x0 allowing NotSee
source_no_user2 ArmFull.Functions.CheckExceptionCatch : fun x0 => CheckExceptionCatch x0 allowing NotSee
source_no_user2 ArmFull.Functions.GetCurrentEXLOCKEN : fun x0 => GetCurrentEXLOCKEN x0 allowing NotSee
source_no_user2 ArmFull.Functions.BRBEException : fun x0 x1 x2 x3 x4 => BRBEException x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TakeException : fun x0 x1 x2 x3 => AArch64_TakeException x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_SystemAccessTrap : fun x0 x1 => AArch64_SystemAccessTrap x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field : fun x0 => __get_selected_SPMACCESSR_EL1_field x0 allowing NotSee
source_no_user2 ArmFull.Functions.__get_selected_SPMACCESSR_EL2_field : fun x0 => __get_selected_SPMACCESSR_EL2_field x0 allowing NotSee
source_no_user2 ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_2a6f6484aeebace8 : fun x0 x1 x2 x3 x4 x5 x6 => SPMEVCNTR_EL0_SysRegRead_2a6f6484aeebace8 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_2a5f7477440a0d8c : fun x0 x1 x2 x3 x4 x5 x6 => SPMEVCNTR_EL0_SysRegRead_2a5f7477440a0d8c x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatHCX : fun x0 => HaveFeatHCX x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsHCRXEL2Enabled : fun x0 => IsHCRXEL2Enabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.Have16bitVMID : fun x0 => Have16bitVMID x0 allowing NotSee
source_no_user2 ArmFull.Functions.VTTBR_EL2_read : fun x0 => VTTBR_EL2_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.VMID_read : fun x0 => VMID_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.read_gpr : fun x0 => read_gpr x0 allowing NotSee
source_no_user2 ArmFull.Functions.get_R : fun x0 => get_R x0 allowing NotSee
source_no_user2 ArmFull.Functions.X_read : fun x0 x1 => X_read x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBI_VAA : fun x0 x1 x2 x3 x4 x5 x6 => AArch64_TLBI_VAA x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_VAALE1OS_SysOpsWrite_0f5703d12bddab98 : fun x0 x1 x2 x3 x4 x5 x6 => TLBI_VAALE1OS_SysOpsWrite_0f5703d12bddab98 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_AccessType : fun x0 x1 => undefined_AccessType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_CacheOp : fun x0 x1 => undefined_CacheOp x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_CacheOpScope : fun x0 x1 => undefined_CacheOpScope x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_CacheType : fun x0 x1 => undefined_CacheType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_Shareability : fun x0 x1 => undefined_Shareability x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_CachePASpace : fun x0 x1 => undefined_CachePASpace x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_CacheRecord : fun x0 x1 => undefined_CacheRecord x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.GetCacheInfo : fun x0 x1 => GetCacheInfo x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.DecodeSW : fun x0 x1 => DecodeSW x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.CACHE_OP : fun x0 => CACHE_OP x0 allowing NotSee
source_no_user2 ArmFull.Functions.TTBR0_EL2_read : fun x0 => TTBR0_EL2_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TTBR1_Type : fun x0 x1 => undefined_TTBR1_Type x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.TTBR1_read : fun x0 => TTBR1_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.TTBR1_EL1_read : fun x0 => TTBR1_EL1_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TTBR0_Type : fun x0 x1 => undefined_TTBR0_Type x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.TTBR0_read : fun x0 => TTBR0_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.TTBR0_EL1_read : fun x0 => TTBR0_EL1_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TTBCR_Type : fun x0 x1 => undefined_TTBCR_Type x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.TTBCR_NS_read : fun x0 => TTBCR_NS_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.TTBCR_read : fun x0 => TTBCR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_CONTEXTIDR_Type : fun x0 x1 => undefined_CONTEXTIDR_Type x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.CONTEXTIDR_NS_read : fun x0 => CONTEXTIDR_NS_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.CONTEXTIDR_read : fun x0 => CONTEXTIDR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.ASID_read : fun x0 => ASID_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.DCInstNeedsTranslation : fun x0 => DCInstNeedsTranslation x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_MemAtomicOp : fun x0 x1 => undefined_MemAtomicOp x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_VARange : fun x0 x1 => undefined_VARange x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_PARTIDspaceType : fun x0 x1 => undefined_PARTIDspaceType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_MPAMinfo : fun x0 x1 => undefined_MPAMinfo x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_AccessDescriptor : fun x0 x1 => undefined_AccessDescriptor x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.MPAM3_EL3_read : fun x0 => MPAM3_EL3_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.MPAM1_EL1_read : fun x0 => MPAM1_EL1_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.MPAMisEnabled : fun x0 => MPAMisEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.DefaultMPAMinfo : fun x0 => DefaultMPAMinfo x0 allowing NotSee
source_no_user2 ArmFull.Functions.BadMode : fun x0 => BadMode x0 allowing NotSee
source_no_user2 ArmFull.Functions.EffectiveSCR_EL3_NSE : fun x0 => EffectiveSCR_EL3_NSE x0 allowing NotSee
source_no_user2 ArmFull.Functions.ELFromM32 : fun x0 => ELFromM32 x0 allowing NotSee
source_no_user2 ArmFull.Functions.UsePrimarySpaceEL2 : fun x0 => UsePrimarySpaceEL2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.UsePrimarySpaceEL10 : fun x0 => UsePrimarySpaceEL10 x0 allowing NotSee
source_no_user2 ArmFull.Functions.AltPIdSecure : fun x0 x1 => AltPIdSecure x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AltPIdRealm : fun x0 x1 => AltPIdRealm x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AltPARTIDspace : fun x0 x1 x2 => AltPARTIDspace x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.HaveMPAMv0p1Ext : fun x0 => HaveMPAMv0p1Ext x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveMPAMv1p1Ext : fun x0 => HaveMPAMv1p1Ext x0 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_PARTIDtype : fun x0 => __UNKNOWN_PARTIDtype x0 allowing NotSee
source_no_user2 ArmFull.Functions.getMPAM_PARTID : fun x0 x1 x2 => getMPAM_PARTID x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.MPAMisVirtual : fun x0 => MPAMisVirtual x0 allowing NotSee
source_no_user2 ArmFull.Functions.mapvpmw : fun x0 => mapvpmw x0 allowing NotSee
source_no_user2 ArmFull.Functions.MAP_vPARTID : fun x0 => MAP_vPARTID x0 allowing NotSee
source_no_user2 ArmFull.Functions.genPARTID : fun x0 x1 x2 => genPARTID x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_PMGtype : fun x0 => __UNKNOWN_PMGtype x0 allowing NotSee
end
end IsaWitness.Std.Cycle.Proof.NoUserSum
