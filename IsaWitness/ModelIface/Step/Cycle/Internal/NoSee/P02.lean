/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.NoSee.P01

/-! # No `Error_See` summaries, part 2 of 22 (D812 / decision 235) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser IsaWitness.ModelIface.Step.CallNoSee
namespace IsaWitness.ModelIface.Step.NoUserSum
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
public section
source_no_user2 ArmFull.Functions.getMPAM_PMG : fun x0 x1 x2 => getMPAM_PMG x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.genPMG : fun x0 x1 x2 x3 => genPMG x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.genMPAM : fun x0 x1 x2 x3 => genMPAM x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.GenMPAMatEL : fun x0 x1 => GenMPAMatEL x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.GenMPAMcurEL : fun x0 => GenMPAMcurEL x0 allowing NotSee
source_no_user2 ArmFull.Functions.NewAccDesc : fun x0 => NewAccDesc x0 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAccDescDC : fun x0 => CreateAccDescDC x0 allowing NotSee
source_no_user2 ArmFull.Functions.TranslationRegime : fun x0 => TranslationRegime x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TGx : fun x0 x1 => undefined_TGx x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TLBContext :
  fun x0 x1 => undefined_TLBContext x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.HaveCommonNotPrivateTransExt :
  fun x0 => HaveCommonNotPrivateTransExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBContextEL3 :
  fun x0 x1 x2 => AArch64_TLBContextEL3 x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBContextEL2 :
  fun x0 x1 x2 => AArch64_TLBContextEL2 x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBContextEL20 :
  fun x0 x1 x2 => AArch64_TLBContextEL20 x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBContextEL10 :
  fun x0 x1 x2 => AArch64_TLBContextEL10 x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_GetS1TLBContext :
  fun x0 x1 x2 x3 => AArch64_GetS1TLBContext x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_GetTranslationStartInfo :
  fun x0 x1 x2 x3 x4 => AArch64_GetTranslationStartInfo x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.start_translation : fun x0 => start_translation x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_Fault :
  fun x0 x1 => undefined_Fault x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_GPCF : fun x0 x1 => undefined_GPCF x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_GPCFRecord :
  fun x0 x1 => undefined_GPCFRecord x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_ErrorState :
  fun x0 x1 => undefined_ErrorState x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_FaultRecord :
  fun x0 x1 => undefined_FaultRecord x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.GPCNoFault : fun x0 => GPCNoFault x0 allowing NotSee
source_no_user2 ArmFull.Functions.NoFault__1 : fun x0 => NoFault__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_MemType :
  fun x0 x1 => undefined_MemType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_DeviceType :
  fun x0 x1 => undefined_DeviceType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_MemAttrHints :
  fun x0 x1 => undefined_MemAttrHints x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_MemTagType :
  fun x0 x1 => undefined_MemTagType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_MemoryAttributes :
  fun x0 x1 => undefined_MemoryAttributes x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_AddressDescriptor :
  fun x0 x1 => undefined_AddressDescriptor x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_SDFType :
  fun x0 x1 => undefined_SDFType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_Permissions :
  fun x0 x1 => undefined_Permissions x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TTWState :
  fun x0 x1 => undefined_TTWState x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TLBRecord :
  fun x0 x1 => undefined_TLBRecord x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_TLBLine :
  fun x0 x1 => undefined_TLBLine x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1Enabled :
  fun x0 x1 => AArch64_S1Enabled x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_MAIRType :
  fun x0 x1 => undefined_MAIRType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_S1PIRType :
  fun x0 x1 => undefined_S1PIRType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_S1TTWParams :
  fun x0 x1 => undefined_S1TTWParams x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.PhysicalCountInt : fun x0 => PhysicalCountInt x0 allowing NotSee
source_no_user2 ArmFull.Functions.ImpDefBits : fun x0 x1 => ImpDefBits x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.__IMPDEF_bits : fun x0 x1 => __IMPDEF_bits x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_HaveS1TG : fun x0 => AArch64_HaveS1TG x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1DecodeTG0 :
  fun x0 => AArch64_S1DecodeTG0 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveAIEExt : fun x0 => HaveAIEExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_HaveHPDExt :
  fun x0 => AArch64_HaveHPDExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveAccessFlagUpdateExt :
  fun x0 => HaveAccessFlagUpdateExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveDirtyBitModifierExt :
  fun x0 => HaveDirtyBitModifierExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.Have128BitDescriptorExt :
  fun x0 => Have128BitDescriptorExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveS1PIExt : fun x0 => HaveS1PIExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveMTE4Ext : fun x0 => HaveMTE4Ext x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveTHExt : fun x0 => HaveTHExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveAccessFlagUpdateForTableExt :
  fun x0 => HaveAccessFlagUpdateForTableExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatMEC : fun x0 => HaveFeatMEC x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1TTWParamsEL3 :
  fun x0 => AArch64_S1TTWParamsEL3 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatTCR2 : fun x0 => HaveFeatTCR2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsTCR2EL2Enabled : fun x0 => IsTCR2EL2Enabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatSCTLR2 : fun x0 => HaveFeatSCTLR2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.IsSCTLR2EL2Enabled :
  fun x0 => IsSCTLR2EL2Enabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1TTWParamsEL2 :
  fun x0 => AArch64_S1TTWParamsEL2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveE0PDExt : fun x0 => HaveE0PDExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1DecodeTG1 :
  fun x0 => AArch64_S1DecodeTG1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt :
  fun x0 => HaveTrapLoadStoreMultipleDeviceExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveFeatCMOW : fun x0 => HaveFeatCMOW x0 allowing NotSee
source_no_user2 ArmFull.Functions.HavePAN3Ext : fun x0 => HavePAN3Ext x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1TTWParamsEL20 :
  fun x0 x1 => AArch64_S1TTWParamsEL20 x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.IsTCR2EL1Enabled : fun x0 => IsTCR2EL1Enabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveMTE2Ext : fun x0 => HaveMTE2Ext x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickALUEXCEPTIONRETURN :
  fun x0 => C47PickALUEXCEPTIONRETURN x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickBASEOVERLAP :
  fun x0 => C47PickBASEOVERLAP x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickBPNOTCTXCMP :
  fun x0 => C47PickBPNOTCTXCMP x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickBPNOTIMPL : fun x0 => C47PickBPNOTIMPL x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickDATAOVERLAP :
  fun x0 => C47PickDATAOVERLAP x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickDEVICETAGSTORE :
  fun x0 => C47PickDEVICETAGSTORE x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickDEVPAGE2 : fun x0 => C47PickDEVPAGE2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickINSTRDEVICE :
  fun x0 => C47PickINSTRDEVICE x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickLDPOVERLAP : fun x0 => C47PickLDPOVERLAP x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickLS64UNSUPPORTED :
  fun x0 => C47PickLS64UNSUPPORTED x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickMOPSOVERLAP31 :
  fun x0 => C47PickMOPSOVERLAP31 x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickNVNV1 : fun x0 => C47PickNVNV1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickRESBPMASK : fun x0 => C47PickRESBPMASK x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickRESTnSZ : fun x0 => C47PickRESTnSZ x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickRESWPMASK : fun x0 => C47PickRESWPMASK x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickS2RESMEMATTR :
  fun x0 => C47PickS2RESMEMATTR x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickSMD : fun x0 => C47PickSMD x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickShareability :
  fun x0 => C47PickShareability x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickVMSR : fun x0 => C47PickVMSR x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickWBOVERLAPLD :
  fun x0 => C47PickWBOVERLAPLD x0 allowing NotSee
source_no_user2 ArmFull.Functions.C47PickWBOVERLAPST :
  fun x0 => C47PickWBOVERLAPST x0 allowing NotSee
source_no_user2 ArmFull.Functions.ConstrainUnpredictable :
  fun x0 => ConstrainUnpredictable x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1TTWParamsEL10 :
  fun x0 => AArch64_S1TTWParamsEL10 x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_GetS1TTWParams :
  fun x0 x1 x2 => AArch64_GetS1TTWParams x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.SetInGuardedPage : fun x0 => SetInGuardedPage x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1ICacheEnabled :
  fun x0 => AArch64_S1ICacheEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_PAMax : fun x0 => AArch64_PAMax x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1HasAlignmentFault :
  fun x0 x1 x2 x3 => AArch64_S1HasAlignmentFault x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_AddressDescriptor :
  fun x0 => __UNKNOWN_AddressDescriptor x0 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_AccessDescriptor :
  fun x0 => __UNKNOWN_AccessDescriptor x0 allowing NotSee
source_no_user2 ArmFull.Functions.NoFault : fun x0 => NoFault x0 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAddressDescriptor :
  fun x0 x1 x2 => CreateAddressDescriptor x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1DisabledOutputMECID :
  fun x0 x1 x2 => AArch64_S1DisabledOutputMECID x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1DisabledOutput :
  fun x0 x1 x2 x3 x4 => AArch64_S1DisabledOutput x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.Have56BitVAExt : fun x0 => Have56BitVAExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.Have52BitVAExt : fun x0 => Have52BitVAExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1MinTxSZ :
  fun x0 x1 x2 x3 => AArch64_S1MinTxSZ x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.HaveSmallTranslationTableExt :
  fun x0 => HaveSmallTranslationTableExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_MaxTxSZ : fun x0 => AArch64_MaxTxSZ x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1TxSZFaults :
  fun x0 x1 => AArch64_S1TxSZFaults x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_TLBLine : fun x0 => __UNKNOWN_TLBLine x0 allowing NotSee
source_no_user2 ArmFull.Functions.S1TLBLookup : fun x0 => S1TLBLookup x0 allowing NotSee
source_no_user2 ArmFull.Functions.ContiguousSize :
  fun x0 x1 x2 => ContiguousSize x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.StageOA : fun x0 x1 x2 x3 => StageOA x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.Have56BitPAExt : fun x0 => Have56BitPAExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.Have52BitPAExt : fun x0 => Have52BitPAExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_PhysicalAddressSize :
  fun x0 x1 x2 => AArch64_PhysicalAddressSize x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_OAOutOfRange :
  fun x0 x1 x2 x3 => AArch64_OAOutOfRange x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1EPD : fun x0 x1 => AArch64_S1EPD x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_TTWState :
  fun x0 => __UNKNOWN_TTWState x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1TTBR : fun x0 x1 => AArch64_S1TTBR x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.DecodeShareability :
  fun x0 => DecodeShareability x0 allowing NotSee
source_no_user2 ArmFull.Functions.DecodeSDFAttr : fun x0 => DecodeSDFAttr x0 allowing NotSee
source_no_user2 ArmFull.Functions.WalkMemAttrs :
  fun x0 x1 x2 => WalkMemAttrs x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1InitialTTWState :
  fun x0 x1 x2 x3 => AArch64_S1InitialTTWState x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TTWalkMECID :
  fun x0 x1 x2 => AArch64_TTWalkMECID x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1DCacheEnabled :
  fun x0 => AArch64_S1DCacheEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.NormalNCMemAttr : fun x0 => NormalNCMemAttr x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_DescriptorType :
  fun x0 x1 => undefined_DescriptorType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S1SLTTEntryAddress :
  fun x0 x1 x2 x3 => AArch64_S1SLTTEntryAddress x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAccDescS1TTW :
  fun x0 x1 x2 => CreateAccDescS1TTW x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_S2PIRType :
  fun x0 x1 => undefined_S2PIRType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_S2TTWParams :
  fun x0 x1 => undefined_S2TTWParams x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.HaveGTGExt : fun x0 => HaveGTGExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_HaveS2TG : fun x0 => AArch64_HaveS2TG x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2DecodeTG0 :
  fun x0 => AArch64_S2DecodeTG0 x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveStage2MemAttrControl :
  fun x0 => HaveStage2MemAttrControl x0 allowing NotSee
source_no_user2 ArmFull.Functions.HaveS2PIExt : fun x0 => HaveS2PIExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_NSS2TTWParams :
  fun x0 => AArch64_NSS2TTWParams x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_SS2TTWParams :
  fun x0 x1 => AArch64_SS2TTWParams x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_RLS2TTWParams :
  fun x0 => AArch64_RLS2TTWParams x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_GetS2TTWParams :
  fun x0 x1 x2 => AArch64_GetS2TTWParams x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2MinTxSZ :
  fun x0 x1 x2 x3 => AArch64_S2MinTxSZ x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2TxSZFaults :
  fun x0 x1 => AArch64_S2TxSZFaults x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2InvalidSL :
  fun x0 => AArch64_S2InvalidSL x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2StartLevel :
  fun x0 => AArch64_S2StartLevel x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_S2InconsistentSL :
  fun x0 => AArch64_S2InconsistentSL x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_GetS2TLBContext :
  fun x0 x1 x2 => AArch64_GetS2TLBContext x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.S2TLBLookup : fun x0 => S2TLBLookup x0 allowing NotSee
source_no_user2 ArmFull.Functions.DecodeDevice : fun x0 => DecodeDevice x0 allowing NotSee
source_no_user2 ArmFull.Functions.S2MemTagType : fun x0 x1 => S2MemTagType x0 x1 allowing NotSee
end
end IsaWitness.ModelIface.Step.NoUserSum
