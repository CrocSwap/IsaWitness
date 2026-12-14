/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.NoSee.P02

/-! # No `Error_See` summaries, part 3 of 22 (D812 / decision 235) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser IsaWitness.ModelIface.Step.CallNoSee
namespace IsaWitness.ModelIface.Step.NoUserSum
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
public section
source_no_user2 ArmFull.Functions.AArch64_SS2InitialTTWState :
  fun x0 x1 => AArch64_SS2InitialTTWState x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2InitialTTWState :
  fun x0 x1 => AArch64_S2InitialTTWState x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAccDescS2TTW :
  fun x0 => CreateAccDescS2TTW x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2SLTTEntryAddress :
  fun x0 x1 x2 => AArch64_S2SLTTEntryAddress x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_GPTEntry :
  fun x0 x1 => undefined_GPTEntry x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.DecodePPS : fun x0 => DecodePPS x0 allowing NotSee
source_no_user2 ArmFull.Functions.GPCRegistersConsistent :
  fun x0 => GPCRegistersConsistent x0 allowing NotSee
source_no_user2 ArmFull.Functions.GPCFault : fun x0 x1 => GPCFault x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AbovePPS : fun x0 => AbovePPS x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_GPTTLBLine :
  fun x0 x1 => undefined_GPTTLBLine x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_PGSe : fun x0 x1 => undefined_PGSe x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.DecodePGS : fun x0 => DecodePGS x0 allowing NotSee
source_no_user2 ArmFull.Functions.GPTL0Size : fun x0 => GPTL0Size x0 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAccDescGPTW : fun x0 => CreateAccDescGPTW x0 allowing NotSee
source_no_user2 ArmFull.Functions.GPTLevel0Index : fun x0 => GPTLevel0Index x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_PhysMemRetStatus :
  fun x0 x1 => undefined_PhysMemRetStatus x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAccDescGPR :
  fun x0 x1 x2 x3 => CreateAccDescGPR x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.gic_read_ram : fun x0 => gic_read_ram x0 allowing NotSee
source_no_user2 ArmFull.Functions.__GIC_AcknowledgeInterrupt :
  fun x0 => __GIC_AcknowledgeInterrupt x0 allowing NotSee
source_no_user2 ArmFull.Functions.__ReadGIC : fun x0 => __ReadGIC x0 allowing NotSee
source_no_user2 ArmFull.Functions.PhysMemRead :
  fun x0 x1 x2 x3 => PhysMemRead x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_GPTEntry :
  fun x0 => __UNKNOWN_GPTEntry x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_GPTTable :
  fun x0 x1 => undefined_GPTTable x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.GPIValid : fun x0 => GPIValid x0 allowing NotSee
source_no_user2 ArmFull.Functions.DecodeGPTBlock : fun x0 x1 => DecodeGPTBlock x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_GPTTable :
  fun x0 => __UNKNOWN_GPTTable x0 allowing NotSee
source_no_user2 ArmFull.Functions.DecodeGPTTable : fun x0 x1 => DecodeGPTTable x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.GPTLevel1Index : fun x0 => GPTLevel1Index x0 allowing NotSee
source_no_user2 ArmFull.Functions.DecodeGPTContiguous :
  fun x0 x1 => DecodeGPTContiguous x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.GPIIndex : fun x0 => GPIIndex x0 allowing NotSee
source_no_user2 ArmFull.Functions.DecodeGPTGranules :
  fun x0 x1 x2 => DecodeGPTGranules x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_GPTTLBLine :
  fun x0 => __UNKNOWN_GPTTLBLine x0 allowing NotSee
source_no_user2 ArmFull.Functions.GPTTLBLookup : fun x0 x1 => GPTTLBLookup x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.GPTWalk : fun x0 x1 => GPTWalk x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.GPICheck : fun x0 x1 => GPICheck x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.TLBIncludesGPT : fun x0 => TLBIncludesGPT x0 allowing NotSee
source_no_user2 ArmFull.Functions.GranuleProtectionCheck :
  fun x0 x1 => GranuleProtectionCheck x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.IsExternalSyncAbort :
  fun x0 => IsExternalSyncAbort x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsExternalSyncAbort__1 :
  fun x0 => IsExternalSyncAbort__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsExternalAbortTakenSynchronously :
  fun x0 x1 x2 x3 x4 => IsExternalAbortTakenSynchronously x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.HaveRASExt : fun x0 => HaveRASExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HandleExternalTTWAbort :
  fun x0 x1 x2 x3 x4 x5 => HandleExternalTTWAbort x0 x1 x2 x3 x4 x5 allowing NotSee
source_no_user2 ArmFull.Functions.FetchDescriptor :
  fun x0 x1 x2 x3 x4 x5 => FetchDescriptor x0 x1 x2 x3 x4 x5 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_BlockDescSupported :
  fun x0 x1 x2 x3 => AArch64_BlockDescSupported x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TTEntryAddress :
  fun x0 x1 x2 x3 x4 x5 x6 => AArch64_TTEntryAddress x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.HaveBlockBBM : fun x0 => HaveBlockBBM x0 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_integer : fun x0 => __UNKNOWN_integer x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_BlockBBMSupportLevel :
  fun x0 => AArch64_BlockBBMSupportLevel x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveExtendedExecuteNeverExt :
  fun x0 => HaveExtendedExecuteNeverExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveS2POExt : fun x0 => HaveS2POExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveMTEPermExt : fun x0 => HaveMTEPermExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.S2DecodeCacheability :
  fun x0 => S2DecodeCacheability x0 allowing NotSee
source_no_user2 ArmFull.Functions.S2DecodeMemAttrs :
  fun x0 x1 x2 => S2DecodeMemAttrs x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAccDescTTEUpdate :
  fun x0 => CreateAccDescTTEUpdate x0 allowing NotSee
source_no_user2 ArmFull.Functions.__GIC_ClearActiveInterrupt :
  fun x0 => __GIC_ClearActiveInterrupt x0 allowing NotSee
source_no_user2 ArmFull.Functions.__WriteGIC : fun x0 x1 => __WriteGIC x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.PhysMemWrite :
  fun x0 x1 x2 x3 x4 => PhysMemWrite x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_ContiguousBitFaults :
  fun x0 x1 x2 x3 => AArch64_ContiguousBitFaults x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2Walk :
  fun x0 x1 x2 x3 x4 x5 => AArch64_S2Walk x0 x1 x2 x3 x4 x5 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2HasAlignmentFault :
  fun x0 x1 x2 => AArch64_S2HasAlignmentFault x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_S2AccessControls :
  fun x0 x1 => undefined_S2AccessControls x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2IndirectBasePermissions :
  fun x0 x1 => AArch64_S2IndirectBasePermissions x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2OverlayPermissions :
  fun x0 x1 => AArch64_S2OverlayPermissions x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2DirectBasePermissions :
  fun x0 x1 => AArch64_S2DirectBasePermissions x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2ComputePermissions :
  fun x0 x1 x2 => AArch64_S2ComputePermissions x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2CheckPermissions :
  fun x0 x1 x2 x3 x4 => AArch64_S2CheckPermissions x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_SettingAccessFlagPermitted :
  fun x0 => AArch64_SettingAccessFlagPermitted x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_SettingDirtyStatePermitted :
  fun x0 => AArch64_SettingDirtyStatePermitted x0 allowing NotSee
source_no_user2 ArmFull.Functions.S2CombineS1AttrHints :
  fun x0 x1 => S2CombineS1AttrHints x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.S2CombineS1MemAttrs :
  fun x0 x1 x2 => S2CombineS1MemAttrs x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2Translate :
  fun x0 x1 x2 x3 x4 x5 => AArch64_S2Translate x0 x1 x2 x3 x4 x5 allowing NotSee
source_no_user2 ArmFull.Functions.DecodePASpace : fun x0 x1 => DecodePASpace x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_MAIRAttr :
  fun x0 x1 x2 => AArch64_MAIRAttr x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatXS : fun x0 => HaveFeatXS x0 allowing NotSee
source_no_user2 ArmFull.Functions.S1ConstrainUnpredictableRESMAIR :
  fun x0 x1 => S1ConstrainUnpredictableRESMAIR x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.C27bMAIR : fun x0 => C27bMAIR x0 allowing NotSee
source_no_user2 ArmFull.Functions.DecodeLDFAttr : fun x0 => DecodeLDFAttr x0 allowing NotSee
source_no_user2 ArmFull.Functions.S1DecodeMemAttrs :
  fun x0 x1 x2 x3 => S1DecodeMemAttrs x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.HaveS1POExt : fun x0 => HaveS1POExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1POEnabled :
  fun x0 => AArch64_S1POEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1E0POEnabled :
  fun x0 x1 => AArch64_S1E0POEnabled x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1Walk :
  fun x0 x1 x2 x3 x4 x5 => AArch64_S1Walk x0 x1 x2 x3 x4 x5 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_S1AccessControls :
  fun x0 x1 => undefined_S1AccessControls x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1IndirectBasePermissions :
  fun x0 x1 x2 x3 => AArch64_S1IndirectBasePermissions x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1DirectBasePermissions :
  fun x0 x1 x2 x3 => AArch64_S1DirectBasePermissions x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_S1PORType :
  fun x0 x1 => undefined_S1PORType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1POR : fun x0 => AArch64_S1POR x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1OverlayPermissions :
  fun x0 x1 x2 => AArch64_S1OverlayPermissions x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1ComputePermissions :
  fun x0 x1 x2 x3 => AArch64_S1ComputePermissions x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1CheckPermissions :
  fun x0 x1 x2 x3 x4 => AArch64_S1CheckPermissions x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1Translate :
  fun x0 x1 x2 x3 x4 => AArch64_S1Translate x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.CreateFaultyAddressDescriptor :
  fun x0 x1 => CreateFaultyAddressDescriptor x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_FullTranslate :
  fun x0 x1 x2 => AArch64_FullTranslate x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom :
  fun x0 x1 x2 => AArch64_GenerateDebugExceptionsFrom x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_GenerateDebugExceptions :
  fun x0 => AArch64_GenerateDebugExceptions x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaltOnBreakpointOrWatchpoint :
  fun x0 => HaltOnBreakpointOrWatchpoint x0 allowing NotSee
source_no_user2 ArmFull.Functions.NumWatchpointsImplemented :
  fun x0 => NumWatchpointsImplemented x0 allowing NotSee
source_no_user2 ArmFull.Functions.EDSCR2_read : fun x0 => EDSCR2_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.NumBreakpointsImplemented :
  fun x0 => NumBreakpointsImplemented x0 allowing NotSee
source_no_user2 ArmFull.Functions.SelfHostedExtendedBPWPEnabled :
  fun x0 => SelfHostedExtendedBPWPEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsWatchpointEnabled :
  fun x0 => IsWatchpointEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.C27bReservedControl :
  fun x0 x1 x2 x3 x4 => C27bReservedControl x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.C27bConstrainControl :
  fun x0 => C27bConstrainControl x0 allowing NotSee
source_no_user2 ArmFull.Functions.CheckValidStateMatch :
  fun x0 x1 x2 x3 x4 => CheckValidStateMatch x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.NumContextAwareBreakpointsImplemented :
  fun x0 => NumContextAwareBreakpointsImplemented x0 allowing NotSee
source_no_user2 ArmFull.Functions.ContextMatchingBreakpointRange :
  fun x0 => ContextMatchingBreakpointRange x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsContextMatchingBreakpoint :
  fun x0 => IsContextMatchingBreakpoint x0 allowing NotSee
source_no_user2 ArmFull.Functions.ConstrainUnpredictableInteger :
  fun x0 x1 x2 => ConstrainUnpredictableInteger x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.IsBreakpointEnabled :
  fun x0 => IsBreakpointEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatABLE : fun x0 => HaveFeatABLE x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveV82Debug : fun x0 => HaveV82Debug x0 allowing NotSee
source_no_user2 ArmFull.Functions.C27bReservedBP64 :
  fun x0 x1 x2 => C27bReservedBP64 x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.C27bReservedBP32 :
  fun x0 x1 => C27bReservedBP32 x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.C27bConstrainBP :
  fun x0 x1 => C27bConstrainBP x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_ReservedBreakpointType :
  fun x0 x1 x2 => AArch64_ReservedBreakpointType x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.DebugAddrTop : fun x0 => DebugAddrTop x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_BreakpointValueMatch :
  fun x0 x1 x2 x3 => AArch64_BreakpointValueMatch x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_StateMatch :
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => AArch64_StateMatch x0 x1 x2 x3 x4 x5 x6 x7 x8 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_WatchpointByteMatch :
  fun x0 x1 => AArch64_WatchpointByteMatch x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_WatchpointMatch :
  fun x0 x1 x2 x3 => AArch64_WatchpointMatch x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_CheckWatchpoint :
  fun x0 x1 x2 x3 => AArch64_CheckWatchpoint x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_BreakpointMatch :
  fun x0 x1 x2 x3 => AArch64_BreakpointMatch x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_CheckBreakpoint :
  fun x0 x1 x2 x3 => AArch64_CheckBreakpoint x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_CheckDebug :
  fun x0 x1 x2 => AArch64_CheckDebug x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.end_translation : fun x0 => end_translation x0 allowing NotSee
source_no_user2 ArmFull.Functions.SPEStopCounter : fun x0 => SPEStopCounter x0 allowing NotSee
source_no_user2 ArmFull.Functions.SPEStartCounter : fun x0 => SPEStartCounter x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TranslateAddress :
  fun x0 x1 x2 x3 => AArch64_TranslateAddress x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.IsDebugException : fun x0 => IsDebugException x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsExternalAbort : fun x0 => IsExternalAbort x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsExternalAbort__1 :
  fun x0 => IsExternalAbort__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsSecondStage : fun x0 => IsSecondStage x0 allowing NotSee
source_no_user2 ArmFull.Functions.ExtAbortToA64 : fun x0 => ExtAbortToA64 x0 allowing NotSee
source_no_user2 ArmFull.Functions.FaultIsCorrected : fun x0 => FaultIsCorrected x0 allowing NotSee
source_no_user2 ArmFull.Functions.ErrorIsContained : fun x0 => ErrorIsContained x0 allowing NotSee
source_no_user2 ArmFull.Functions.ReportErrorAsUC : fun x0 => ReportErrorAsUC x0 allowing NotSee
source_no_user2 ArmFull.Functions.ErrorIsSynchronized :
  fun x0 => ErrorIsSynchronized x0 allowing NotSee
source_no_user2 ArmFull.Functions.StateIsRecoverable :
  fun x0 => StateIsRecoverable x0 allowing NotSee
source_no_user2 ArmFull.Functions.ReportErrorAsUEU : fun x0 => ReportErrorAsUEU x0 allowing NotSee
source_no_user2 ArmFull.Functions.ActionRequired : fun x0 => ActionRequired x0 allowing NotSee
source_no_user2 ArmFull.Functions.ReportErrorAsUER : fun x0 => ReportErrorAsUER x0 allowing NotSee
source_no_user2 ArmFull.Functions.ReportErrorAsUncategorized :
  fun x0 => ReportErrorAsUncategorized x0 allowing NotSee
source_no_user2 ArmFull.Functions.ReportErrorAsIMPDEF :
  fun x0 => ReportErrorAsIMPDEF x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_PEErrorState :
  fun x0 => AArch64_PEErrorState x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_EncodeSyncErrorSyndrome :
  fun x0 => AArch64_EncodeSyncErrorSyndrome x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatLS64 : fun x0 => HaveFeatLS64 x0 allowing NotSee
source_no_user2 ArmFull.Functions.LS64InstructionSyndrome :
  fun x0 => LS64InstructionSyndrome x0 allowing NotSee
source_no_user2 ArmFull.Functions.GetLoadStoreType : fun x0 => GetLoadStoreType x0 allowing NotSee
source_no_user2 ArmFull.Functions.EncodeLDFSC : fun x0 x1 => EncodeLDFSC x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_FaultSyndrome :
  fun x0 x1 x2 => AArch64_FaultSyndrome x0 x1 x2 allowing NotSee
end
end IsaWitness.ModelIface.Step.NoUserSum
