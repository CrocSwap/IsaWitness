/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.Interface.Profile
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public section

open IsaWitness.ModelIface.Model
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000

/-! GENERATED (gen/GenGB10Data.lean). Values only; the generator receipt records the inputs. Do not
    edit by hand. -/
/-- Core type per PE (true = Cortex-X925, false = Cortex-A725). -/
def x925ByPe : Vector Bool 20 := #v[false, false, false, false, false, true, true, true, true,
    true, false, false, false, false, false, true, true, true, true, true]

def implementedX925 : Feature → Option Bool
  | .FEAT_AA32EL0 => some false
  | .FEAT_AA32EL1 => some false
  | .FEAT_AA32EL2 => some false
  | .FEAT_AA32EL3 => some false
  | .FEAT_AA64EL0 => some true
  | .FEAT_AA64EL1 => some true
  | .FEAT_AA64EL2 => some true
  | .FEAT_AA64EL3 => some true
  | .FEAT_EL0 => some true
  | .FEAT_EL1 => some true
  | .FEAT_EL2 => some true
  | .FEAT_EL3 => some true
  | .FEAT_AES => some true
  | .FEAT_AdvSIMD => some true
  | .FEAT_CSV2_1p1 => some false
  | .FEAT_CSV2_1p2 => some false
  | .FEAT_CSV2_2 => some true
  | .FEAT_DoubleLock => some false
  | .FEAT_FP => some true
  | .FEAT_GICv3 => some true
  | .FEAT_PCSRv8 => some false
  | .FEAT_PMULL => some true
  | .FEAT_PMUv3 => some true
  | .FEAT_SHA1 => some true
  | .FEAT_SHA256 => some true
  | .FEAT_nTLBPA => some true
  | .FEAT_CRC32 => some true
  | .FEAT_Debugv8p1 => some true
  | .FEAT_HAFDBS => some true
  | .FEAT_HPDS => some true
  | .FEAT_LOR => some true
  | .FEAT_LSE => some true
  | .FEAT_PAN => some true
  | .FEAT_PMUv3p1 => some true
  | .FEAT_RDM => some true
  | .FEAT_VHE => some true
  | .FEAT_VMID16 => some true
  | .FEAT_AA32BF16 => some false
  | .FEAT_AA32HPD => some false
  | .FEAT_AA32I8MM => some false
  | .FEAT_DPB => some true
  | .FEAT_Debugv8p2 => some true
  | .FEAT_F32MM => some false
  | .FEAT_F64MM => some false
  | .FEAT_FP16 => some true
  | .FEAT_HPDS2 => some true
  | .FEAT_I8MM => some true
  | .FEAT_IESB => some true
  | .FEAT_LPA => some false
  | .FEAT_LSMAOC => some false
  | .FEAT_LVA => some false
  | .FEAT_MPAM => some true
  | .FEAT_PAN2 => some true
  | .FEAT_PCSRv8p2 => some true
  | .FEAT_RAS => some true
  | .FEAT_SHA3 => some true
  | .FEAT_SHA512 => some true
  | .FEAT_SM3 => some true
  | .FEAT_SM4 => some true
  | .FEAT_SPE => some true
  | .FEAT_SVE => some true
  | .FEAT_TTCNP => some true
  | .FEAT_UAO => some true
  | .FEAT_VPIPT => some false
  | .FEAT_XNX => some true
  | .FEAT_CCIDX => some true
  | .FEAT_CONSTPACFIELD => some true
  | .FEAT_EPAC => some false
  | .FEAT_FCMA => some true
  | .FEAT_FPAC => some true
  | .FEAT_FPACCOMBINE => some true
  | .FEAT_JSCVT => some true
  | .FEAT_LRCPC => some true
  | .FEAT_NV => some false
  | .FEAT_PACIMP => some false
  | .FEAT_PACQARMA3 => some true
  | .FEAT_PACQARMA5 => some false
  | .FEAT_PAuth => some true
  | .FEAT_SPEv1p1 => some true
  | .FEAT_AMUv1 => some true
  | .FEAT_BBM => some true
  | .FEAT_DIT => some true
  | .FEAT_Debugv8p4 => some true
  | .FEAT_DotProd => some true
  | .FEAT_DoubleFault => some true
  | .FEAT_FHM => some true
  | .FEAT_FlagM => some true
  | .FEAT_IDST => some true
  | .FEAT_LRCPC2 => some true
  | .FEAT_LSE2 => some true
  | .FEAT_NV2 => some false
  | .FEAT_PMUv3p4 => some true
  | .FEAT_RASv1p1 => some true
  | .FEAT_S2FWB => some true
  | .FEAT_SEL2 => some true
  | .FEAT_TLBIOS => some true
  | .FEAT_TLBIRANGE => some true
  | .FEAT_TRF => some true
  | .FEAT_TTL => some true
  | .FEAT_TTST => some true
  | .FEAT_BTI => some true
  | .FEAT_CSV2 => some true
  | .FEAT_CSV3 => some true
  | .FEAT_DPB2 => some true
  | .FEAT_E0PD => some true
  | .FEAT_EVT => some true
  | .FEAT_ExS => some false
  | .FEAT_FRINTTS => some true
  | .FEAT_FlagM2 => some true
  | .FEAT_GTG => some true
  | .FEAT_MTE => some true
  | .FEAT_MTE2 => some false
  | .FEAT_PMUv3p5 => some true
  | .FEAT_RNG => some false
  | .FEAT_RNG_TRAP => some false
  | .FEAT_SB => some true
  | .FEAT_SPECRES => some true
  | .FEAT_SSBS => some true
  | .FEAT_SSBS2 => some true
  | .FEAT_AMUv1p1 => some false
  | .FEAT_BF16 => some true
  | .FEAT_DGH => some true
  | .FEAT_ECV => some true
  | .FEAT_FGT => some true
  | .FEAT_HPMN0 => some true
  | .FEAT_MPAMv0p1 => some false
  | .FEAT_MPAMv1p1 => some true
  | .FEAT_MTPMU => some false
  | .FEAT_PAuth2 => some true
  | .FEAT_TWED => some false
  | .FEAT_AFP => some true
  | .FEAT_EBF16 => some false
  | .FEAT_HCX => some true
  | .FEAT_LPA2 => some false
  | .FEAT_LS64 => some false
  | .FEAT_LS64_ACCDATA => some false
  | .FEAT_LS64_V => some false
  | .FEAT_MTE3 => some false
  | .FEAT_PAN3 => some true
  | .FEAT_PMUv3p7 => some true
  | .FEAT_RPRES => some false
  | .FEAT_SPEv1p2 => some true
  | .FEAT_WFxT => some true
  | .FEAT_XS => some true
  | .FEAT_CMOW => some false
  | .FEAT_Debugv8p8 => some false
  | .FEAT_HBC => some false
  | .FEAT_MOPS => some false
  | .FEAT_NMI => some false
  | .FEAT_PMUv3_TH => some false
  | .FEAT_PMUv3p8 => some false
  | .FEAT_SCTLR2 => some false
  | .FEAT_SPEv1p3 => some false
  | .FEAT_TCR2 => some false
  | .FEAT_TIDCP1 => some false
  | .FEAT_ADERR => some false
  | .FEAT_AIE => some false
  | .FEAT_ANERR => some false
  | .FEAT_CLRBHB => some false
  | .FEAT_CSSC => some false
  | .FEAT_Debugv8p9 => some false
  | .FEAT_DoubleFault2 => some false
  | .FEAT_ECBHB => some true
  | .FEAT_FGT2 => some false
  | .FEAT_HAFT => some false
  | .FEAT_LRCPC3 => some false
  | .FEAT_MTE4 => some false
  | .FEAT_MTE_ASYM_FAULT => some false
  | .FEAT_MTE_CANONICAL_TAGS => some false
  | .FEAT_MTE_PERM => some false
  | .FEAT_MTE_STORE_ONLY => some false
  | .FEAT_PFAR => some false
  | .FEAT_PMUv3_ICNTR => some false
  | .FEAT_PMUv3p9 => some false
  | .FEAT_RASv2 => some false
  | .FEAT_RPRFM => some false
  | .FEAT_S1PIE => some false
  | .FEAT_S1POE => some false
  | .FEAT_S2PIE => some false
  | .FEAT_S2POE => some false
  | .FEAT_SPE_FDS => some false
  | .FEAT_SPEv1p4 => some false
  | .FEAT_THE => some false
  | .FEAT_DoPD => some true
  | .FEAT_ETE => some true
  | .FEAT_SVE2 => some true
  | .FEAT_SVE_AES => some true
  | .FEAT_SVE_BitPerm => some true
  | .FEAT_SVE_PMULL128 => some true
  | .FEAT_SVE_SHA3 => some true
  | .FEAT_SVE_SM4 => some true
  | .FEAT_TME => some false
  | .FEAT_TRBE => some true
  | .FEAT_ETEv1p1 => some true
  | .FEAT_BRBE => some false
  | .FEAT_ETEv1p2 => some false
  | .FEAT_RME => some false
  | .FEAT_SME => some false
  | .FEAT_SME_F64F64 => some false
  | .FEAT_SME_FA64 => some false
  | .FEAT_SME_I16I64 => some false
  | .FEAT_BRBEv1p1 => some false
  | .FEAT_MEC => some false
  | .FEAT_SME2 => some false
  | .FEAT_ABLE => some false
  | .FEAT_D128 => some false
  | .FEAT_EBEP => some false
  | .FEAT_GCS => some false
  | .FEAT_LSE128 => some false
  | .FEAT_LVA3 => some false
  | .FEAT_SME2p1 => some false
  | .FEAT_SME_F16F16 => some false
  | .FEAT_SVE2p1 => some false
  | .FEAT_SVE_B16B16 => some false
  | .FEAT_SYSINSTR128 => some false
  | .FEAT_SYSREG128 => some false
  | _ => none

def implementedA725 : Feature → Option Bool
  | .FEAT_AA32EL0 => some false
  | .FEAT_AA32EL1 => some false
  | .FEAT_AA32EL2 => some false
  | .FEAT_AA32EL3 => some false
  | .FEAT_AA64EL0 => some true
  | .FEAT_AA64EL1 => some true
  | .FEAT_AA64EL2 => some true
  | .FEAT_AA64EL3 => some true
  | .FEAT_EL0 => some true
  | .FEAT_EL1 => some true
  | .FEAT_EL2 => some true
  | .FEAT_EL3 => some true
  | .FEAT_AES => some true
  | .FEAT_AdvSIMD => some true
  | .FEAT_CSV2_1p1 => some false
  | .FEAT_CSV2_1p2 => some false
  | .FEAT_CSV2_2 => some true
  | .FEAT_DoubleLock => some false
  | .FEAT_FP => some true
  | .FEAT_GICv3 => some true
  | .FEAT_PCSRv8 => some false
  | .FEAT_PMULL => some true
  | .FEAT_PMUv3 => some true
  | .FEAT_SHA1 => some true
  | .FEAT_SHA256 => some true
  | .FEAT_nTLBPA => some true
  | .FEAT_CRC32 => some true
  | .FEAT_Debugv8p1 => some true
  | .FEAT_HAFDBS => some true
  | .FEAT_HPDS => some true
  | .FEAT_LOR => some true
  | .FEAT_LSE => some true
  | .FEAT_PAN => some true
  | .FEAT_PMUv3p1 => some true
  | .FEAT_RDM => some true
  | .FEAT_VHE => some true
  | .FEAT_VMID16 => some true
  | .FEAT_AA32BF16 => some false
  | .FEAT_AA32HPD => some false
  | .FEAT_AA32I8MM => some false
  | .FEAT_DPB => some true
  | .FEAT_Debugv8p2 => some true
  | .FEAT_F32MM => some false
  | .FEAT_F64MM => some false
  | .FEAT_FP16 => some true
  | .FEAT_HPDS2 => some true
  | .FEAT_I8MM => some true
  | .FEAT_IESB => some true
  | .FEAT_LPA => some false
  | .FEAT_LSMAOC => some false
  | .FEAT_LVA => some false
  | .FEAT_MPAM => some true
  | .FEAT_PAN2 => some true
  | .FEAT_PCSRv8p2 => some true
  | .FEAT_RAS => some true
  | .FEAT_SHA3 => some true
  | .FEAT_SHA512 => some true
  | .FEAT_SM3 => some true
  | .FEAT_SM4 => some true
  | .FEAT_SPE => some true
  | .FEAT_SVE => some true
  | .FEAT_TTCNP => some true
  | .FEAT_UAO => some true
  | .FEAT_VPIPT => some false
  | .FEAT_XNX => some true
  | .FEAT_CCIDX => some true
  | .FEAT_CONSTPACFIELD => some true
  | .FEAT_EPAC => some false
  | .FEAT_FCMA => some true
  | .FEAT_FPAC => some true
  | .FEAT_FPACCOMBINE => some true
  | .FEAT_JSCVT => some true
  | .FEAT_LRCPC => some true
  | .FEAT_NV => some false
  | .FEAT_PACIMP => some false
  | .FEAT_PACQARMA3 => some true
  | .FEAT_PACQARMA5 => some false
  | .FEAT_PAuth => some true
  | .FEAT_SPEv1p1 => some true
  | .FEAT_AMUv1 => some true
  | .FEAT_BBM => some true
  | .FEAT_DIT => some true
  | .FEAT_Debugv8p4 => some true
  | .FEAT_DotProd => some true
  | .FEAT_DoubleFault => some true
  | .FEAT_FHM => some true
  | .FEAT_FlagM => some true
  | .FEAT_IDST => some true
  | .FEAT_LRCPC2 => some true
  | .FEAT_LSE2 => some true
  | .FEAT_NV2 => some false
  | .FEAT_PMUv3p4 => some true
  | .FEAT_RASv1p1 => some true
  | .FEAT_S2FWB => some true
  | .FEAT_SEL2 => some true
  | .FEAT_TLBIOS => some true
  | .FEAT_TLBIRANGE => some true
  | .FEAT_TRF => some true
  | .FEAT_TTL => some true
  | .FEAT_TTST => some true
  | .FEAT_BTI => some true
  | .FEAT_CSV2 => some true
  | .FEAT_CSV3 => some true
  | .FEAT_DPB2 => some true
  | .FEAT_E0PD => some true
  | .FEAT_EVT => some true
  | .FEAT_ExS => some false
  | .FEAT_FRINTTS => some true
  | .FEAT_FlagM2 => some true
  | .FEAT_GTG => some true
  | .FEAT_MTE => some true
  | .FEAT_MTE2 => some false
  | .FEAT_PMUv3p5 => some true
  | .FEAT_RNG => some false
  | .FEAT_RNG_TRAP => some false
  | .FEAT_SB => some true
  | .FEAT_SPECRES => some true
  | .FEAT_SSBS => some true
  | .FEAT_SSBS2 => some true
  | .FEAT_AMUv1p1 => some false
  | .FEAT_BF16 => some true
  | .FEAT_DGH => some true
  | .FEAT_ECV => some true
  | .FEAT_FGT => some true
  | .FEAT_HPMN0 => some true
  | .FEAT_MPAMv0p1 => some false
  | .FEAT_MPAMv1p1 => some true
  | .FEAT_MTPMU => some false
  | .FEAT_PAuth2 => some true
  | .FEAT_TWED => some false
  | .FEAT_AFP => some true
  | .FEAT_EBF16 => some false
  | .FEAT_HCX => some true
  | .FEAT_LPA2 => some false
  | .FEAT_LS64 => some false
  | .FEAT_LS64_ACCDATA => some false
  | .FEAT_LS64_V => some false
  | .FEAT_MTE3 => some false
  | .FEAT_PAN3 => some true
  | .FEAT_PMUv3p7 => some true
  | .FEAT_RPRES => some false
  | .FEAT_SPEv1p2 => some true
  | .FEAT_WFxT => some true
  | .FEAT_XS => some true
  | .FEAT_CMOW => some false
  | .FEAT_Debugv8p8 => some false
  | .FEAT_HBC => some false
  | .FEAT_MOPS => some false
  | .FEAT_NMI => some false
  | .FEAT_PMUv3_TH => some false
  | .FEAT_PMUv3p8 => some false
  | .FEAT_SCTLR2 => some false
  | .FEAT_SPEv1p3 => some false
  | .FEAT_TCR2 => some false
  | .FEAT_TIDCP1 => some false
  | .FEAT_ADERR => some false
  | .FEAT_AIE => some false
  | .FEAT_ANERR => some false
  | .FEAT_CLRBHB => some false
  | .FEAT_CSSC => some false
  | .FEAT_Debugv8p9 => some false
  | .FEAT_DoubleFault2 => some false
  | .FEAT_ECBHB => some true
  | .FEAT_FGT2 => some false
  | .FEAT_HAFT => some false
  | .FEAT_LRCPC3 => some false
  | .FEAT_MTE4 => some false
  | .FEAT_MTE_ASYM_FAULT => some false
  | .FEAT_MTE_CANONICAL_TAGS => some false
  | .FEAT_MTE_PERM => some false
  | .FEAT_MTE_STORE_ONLY => some false
  | .FEAT_PFAR => some false
  | .FEAT_PMUv3_ICNTR => some false
  | .FEAT_PMUv3p9 => some false
  | .FEAT_RASv2 => some false
  | .FEAT_S1PIE => some false
  | .FEAT_S1POE => some false
  | .FEAT_S2PIE => some false
  | .FEAT_S2POE => some false
  | .FEAT_SPE_FDS => some false
  | .FEAT_SPEv1p4 => some false
  | .FEAT_THE => some false
  | .FEAT_DoPD => some true
  | .FEAT_ETE => some true
  | .FEAT_SVE2 => some true
  | .FEAT_SVE_AES => some true
  | .FEAT_SVE_BitPerm => some true
  | .FEAT_SVE_PMULL128 => some true
  | .FEAT_SVE_SHA3 => some true
  | .FEAT_SVE_SM4 => some true
  | .FEAT_TME => some false
  | .FEAT_TRBE => some true
  | .FEAT_ETEv1p1 => some true
  | .FEAT_BRBE => some false
  | .FEAT_ETEv1p2 => some false
  | .FEAT_RME => some false
  | .FEAT_SME => some false
  | .FEAT_SME_F64F64 => some false
  | .FEAT_SME_FA64 => some false
  | .FEAT_SME_I16I64 => some false
  | .FEAT_BRBEv1p1 => some false
  | .FEAT_MEC => some false
  | .FEAT_SME2 => some false
  | .FEAT_ABLE => some false
  | .FEAT_D128 => some false
  | .FEAT_EBEP => some false
  | .FEAT_GCS => some false
  | .FEAT_LSE128 => some false
  | .FEAT_LVA3 => some false
  | .FEAT_SME2p1 => some false
  | .FEAT_SME_F16F16 => some false
  | .FEAT_SVE2p1 => some false
  | .FEAT_SVE_B16B16 => some false
  | .FEAT_SYSINSTR128 => some false
  | .FEAT_SYSREG128 => some false
  | _ => none

/-- Single-table shape: one decided feature table for the whole chip (the ratified profile rows,
    plus
FEAT_GCS = false), keyed by the model `Feature` enum. -/
def decidedTable : Feature → Option Bool
  | .FEAT_AA32EL0 => some false
  | .FEAT_AA32EL1 => some false
  | .FEAT_AA32EL2 => some false
  | .FEAT_AA32EL3 => some false
  | .FEAT_AA64EL0 => some true
  | .FEAT_AA64EL1 => some true
  | .FEAT_AA64EL2 => some true
  | .FEAT_AA64EL3 => some true
  | .FEAT_EL0 => some true
  | .FEAT_EL1 => some true
  | .FEAT_EL2 => some true
  | .FEAT_EL3 => some true
  | .FEAT_AdvSIMD => some true
  | .FEAT_CSV2_1p1 => some false
  | .FEAT_CSV2_1p2 => some false
  | .FEAT_CSV2_2 => some true
  | .FEAT_DoubleLock => some false
  | .FEAT_FP => some true
  | .FEAT_PCSRv8 => some false
  | .FEAT_PMUv3 => some true
  | .FEAT_nTLBPA => some true
  | .FEAT_CRC32 => some true
  | .FEAT_Debugv8p1 => some true
  | .FEAT_HAFDBS => some true
  | .FEAT_HPDS => some true
  | .FEAT_LOR => some true
  | .FEAT_LSE => some true
  | .FEAT_PAN => some true
  | .FEAT_PMUv3p1 => some true
  | .FEAT_RDM => some true
  | .FEAT_VHE => some true
  | .FEAT_VMID16 => some true
  | .FEAT_AA32BF16 => some false
  | .FEAT_AA32HPD => some false
  | .FEAT_AA32I8MM => some false
  | .FEAT_DPB => some true
  | .FEAT_Debugv8p2 => some true
  | .FEAT_F32MM => some false
  | .FEAT_F64MM => some false
  | .FEAT_FP16 => some true
  | .FEAT_HPDS2 => some true
  | .FEAT_I8MM => some true
  | .FEAT_IESB => some true
  | .FEAT_LPA => some false
  | .FEAT_LSMAOC => some false
  | .FEAT_LVA => some false
  | .FEAT_MPAM => some true
  | .FEAT_PAN2 => some true
  | .FEAT_PCSRv8p2 => some true
  | .FEAT_RAS => some true
  | .FEAT_SVE => some true
  | .FEAT_TTCNP => some true
  | .FEAT_UAO => some true
  | .FEAT_VPIPT => some false
  | .FEAT_XNX => some true
  | .FEAT_CCIDX => some true
  | .FEAT_CONSTPACFIELD => some true
  | .FEAT_EPAC => some false
  | .FEAT_FCMA => some true
  | .FEAT_FPAC => some true
  | .FEAT_FPACCOMBINE => some true
  | .FEAT_JSCVT => some true
  | .FEAT_LRCPC => some true
  | .FEAT_NV => some false
  | .FEAT_PACIMP => some false
  | .FEAT_PACQARMA3 => some true
  | .FEAT_PACQARMA5 => some false
  | .FEAT_PAuth => some true
  | .FEAT_AMUv1 => some true
  | .FEAT_BBM => some true
  | .FEAT_DIT => some true
  | .FEAT_Debugv8p4 => some true
  | .FEAT_DotProd => some true
  | .FEAT_DoubleFault => some true
  | .FEAT_FHM => some true
  | .FEAT_FlagM => some true
  | .FEAT_IDST => some true
  | .FEAT_LRCPC2 => some true
  | .FEAT_LSE2 => some true
  | .FEAT_NV2 => some false
  | .FEAT_PMUv3p4 => some true
  | .FEAT_RASv1p1 => some true
  | .FEAT_S2FWB => some true
  | .FEAT_SEL2 => some true
  | .FEAT_TLBIOS => some true
  | .FEAT_TLBIRANGE => some true
  | .FEAT_TRF => some true
  | .FEAT_TTL => some true
  | .FEAT_TTST => some true
  | .FEAT_BTI => some true
  | .FEAT_CSV2 => some true
  | .FEAT_CSV3 => some true
  | .FEAT_DPB2 => some true
  | .FEAT_E0PD => some true
  | .FEAT_EVT => some true
  | .FEAT_ExS => some false
  | .FEAT_FRINTTS => some true
  | .FEAT_FlagM2 => some true
  | .FEAT_GTG => some true
  | .FEAT_MTE => some true
  | .FEAT_MTE2 => some false
  | .FEAT_PMUv3p5 => some true
  | .FEAT_RNG => some false
  | .FEAT_RNG_TRAP => some false
  | .FEAT_SB => some true
  | .FEAT_SPECRES => some true
  | .FEAT_SSBS => some true
  | .FEAT_SSBS2 => some true
  | .FEAT_AMUv1p1 => some false
  | .FEAT_BF16 => some true
  | .FEAT_DGH => some true
  | .FEAT_ECV => some true
  | .FEAT_FGT => some true
  | .FEAT_HPMN0 => some true
  | .FEAT_MPAMv0p1 => some false
  | .FEAT_MPAMv1p1 => some true
  | .FEAT_MTPMU => some false
  | .FEAT_PAuth2 => some true
  | .FEAT_TWED => some false
  | .FEAT_AFP => some true
  | .FEAT_EBF16 => some false
  | .FEAT_HCX => some true
  | .FEAT_LPA2 => some false
  | .FEAT_LS64 => some false
  | .FEAT_LS64_ACCDATA => some false
  | .FEAT_LS64_V => some false
  | .FEAT_MTE3 => some false
  | .FEAT_PAN3 => some true
  | .FEAT_PMUv3p7 => some true
  | .FEAT_RPRES => some false
  | .FEAT_WFxT => some true
  | .FEAT_XS => some true
  | .FEAT_CMOW => some false
  | .FEAT_Debugv8p8 => some false
  | .FEAT_HBC => some false
  | .FEAT_MOPS => some false
  | .FEAT_NMI => some false
  | .FEAT_PMUv3_TH => some false
  | .FEAT_PMUv3p8 => some false
  | .FEAT_SPEv1p3 => some false
  | .FEAT_TIDCP1 => some false
  | .FEAT_ECBHB => some true
  | .FEAT_DoPD => some true
  | .FEAT_ETE => some true
  | .FEAT_SVE2 => some true
  | .FEAT_SVE_BitPerm => some true
  | .FEAT_TME => some false
  | .FEAT_TRBE => some true
  | .FEAT_ETEv1p1 => some true
  | .FEAT_BRBE => some false
  | .FEAT_ETEv1p2 => some false
  | .FEAT_RME => some false
  | .FEAT_SME => some false
  | .FEAT_SME_F64F64 => some false
  | .FEAT_SME_FA64 => some false
  | .FEAT_SME_I16I64 => some false
  | .FEAT_GCS => some false
  | _ => none

def idRows : List (Nat × IdRegister × RegisterBits 64) := [
  (0, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (0, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (0, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (0, .mpidr, ⟨0xff00ffffff#64, 0x0#64⟩),
  (0, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (1, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (1, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (1, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (1, .mpidr, ⟨0xff00ffffff#64, 0x100#64⟩),
  (1, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (2, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (2, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (2, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (2, .mpidr, ⟨0xff00ffffff#64, 0x200#64⟩),
  (2, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (3, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (3, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (3, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (3, .mpidr, ⟨0xff00ffffff#64, 0x300#64⟩),
  (3, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (4, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (4, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (4, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (4, .mpidr, ⟨0xff00ffffff#64, 0x400#64⟩),
  (4, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (5, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (5, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (5, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (5, .mpidr, ⟨0xff00ffffff#64, 0x500#64⟩),
  (5, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (6, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (6, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (6, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (6, .mpidr, ⟨0xff00ffffff#64, 0x600#64⟩),
  (6, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (7, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (7, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (7, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (7, .mpidr, ⟨0xff00ffffff#64, 0x700#64⟩),
  (7, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (8, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (8, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (8, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (8, .mpidr, ⟨0xff00ffffff#64, 0x800#64⟩),
  (8, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (9, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (9, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (9, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (9, .mpidr, ⟨0xff00ffffff#64, 0x900#64⟩),
  (9, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (10, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (10, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (10, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (10, .mpidr, ⟨0xff00ffffff#64, 0x10000#64⟩),
  (10, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (11, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (11, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (11, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (11, .mpidr, ⟨0xff00ffffff#64, 0x10100#64⟩),
  (11, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (12, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (12, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (12, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (12, .mpidr, ⟨0xff00ffffff#64, 0x10200#64⟩),
  (12, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (13, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (13, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (13, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (13, .mpidr, ⟨0xff00ffffff#64, 0x10300#64⟩),
  (13, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (14, .midr, ⟨0xffffffffffffffff#64, 0x410fd871#64⟩),
  (14, .revidr, ⟨0xffffffffffffffff#64, 0x1#64⟩),
  (14, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (14, .mpidr, ⟨0xff00ffffff#64, 0x10400#64⟩),
  (14, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (15, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (15, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (15, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (15, .mpidr, ⟨0xff00ffffff#64, 0x10500#64⟩),
  (15, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (16, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (16, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (16, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (16, .mpidr, ⟨0xff00ffffff#64, 0x10600#64⟩),
  (16, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (17, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (17, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (17, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (17, .mpidr, ⟨0xff00ffffff#64, 0x10700#64⟩),
  (17, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (18, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (18, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (18, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (18, .mpidr, ⟨0xff00ffffff#64, 0x10800#64⟩),
  (18, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩),
  (19, .midr, ⟨0xffffffffffffffff#64, 0x410fd851#64⟩),
  (19, .revidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (19, .aidr, ⟨0xffffffffffffffff#64, 0x0#64⟩),
  (19, .mpidr, ⟨0xff00ffffff#64, 0x10900#64⟩),
  (19, .aa64mmfr0, ⟨0xf#64, 0x2#64⟩)]

/-- (MIDR, REVIDR) per PE, PE order (single-table shape). -/
def peIds : List (BitVec 64 × BitVec 64) := [
  (0x410fd871#64, 0x1#64),
  (0x410fd871#64, 0x1#64),
  (0x410fd871#64, 0x1#64),
  (0x410fd871#64, 0x1#64),
  (0x410fd871#64, 0x1#64),
  (0x410fd851#64, 0x0#64),
  (0x410fd851#64, 0x0#64),
  (0x410fd851#64, 0x0#64),
  (0x410fd851#64, 0x0#64),
  (0x410fd851#64, 0x0#64),
  (0x410fd871#64, 0x1#64),
  (0x410fd871#64, 0x1#64),
  (0x410fd871#64, 0x1#64),
  (0x410fd871#64, 0x1#64),
  (0x410fd871#64, 0x1#64),
  (0x410fd851#64, 0x0#64),
  (0x410fd851#64, 0x0#64),
  (0x410fd851#64, 0x0#64),
  (0x410fd851#64, 0x0#64),
  (0x410fd851#64, 0x0#64)]

def x925Tlb : TlbBank → TlbPageClass → Option TlbOrganization
  | .instructionL1, .allSizes => some ⟨128, 128⟩
  | .dataL1, .allSizes => some ⟨96, 96⟩
  | .unifiedL2, .allSizes => some ⟨2048, 8⟩
  | _, _ => none

def a725Tlb : TlbBank → TlbPageClass → Option TlbOrganization
  | .instructionL1, .allSizes => some ⟨32, 32⟩
  | .dataL1, .allSizes => some ⟨48, 48⟩
  | .unifiedL2, .medium => some ⟨256, 4⟩
  | .trbe, .allSizes => some ⟨1, 1⟩
  | .spe, .allSizes => some ⟨1, 1⟩
  | _, _ => none

def x925Micro : Microarchitecture where
  tlbBank := x925Tlb
  walkCacheEntries := none
  physicalAddressBits := some (40)
  maxSveVectorBits := some (128)
  maxSmeVectorBits := none
  breakBeforeMake := some (.level2)

def a725Micro : Microarchitecture where
  tlbBank := a725Tlb
  walkCacheEntries := none
  physicalAddressBits := some (40)
  maxSveVectorBits := some (128)
  maxSmeVectorBits := none
  breakBeforeMake := some (.level2)

def x925Errata : Erratum → Option Bool
  | ⟨"Arm", "4193781"⟩ => some true
  | ⟨"Arm", "3324334"⟩ => some true
  | _ => none

def a725Errata : Erratum → Option Bool
  | ⟨"Arm", "3456106"⟩ => some true
  | _ => none

def cache : CacheIndex → Option (CacheGeometry 20)
  | ⟨1, .instruction, 0⟩ => some ⟨256, 4, 64, fun i => (#v[true, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 1⟩ => some ⟨256, 4, 64, fun i => (#v[false, true, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 2⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, true, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 3⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, true, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 4⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, true,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 5⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      true, false, false, false, false, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 6⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, true, false, false, false, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 7⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, true, false, false, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 8⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, true, false, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 9⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, true, false, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 10⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, true, false, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 11⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, false, true, false, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 12⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, false, false, true, false, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 13⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, false, false, false, true, false, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 14⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, true, false, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 15⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, true, false, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 16⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, true, false,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 17⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, true,
          false, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 18⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          true, false] : Vector Bool 20)[i]⟩
  | ⟨1, .instruction, 19⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false, true] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 0⟩ => some ⟨256, 4, 64, fun i => (#v[true, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 1⟩ => some ⟨256, 4, 64, fun i => (#v[false, true, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 2⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, true, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 3⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, true, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 4⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, true, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 5⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, true,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 6⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      true, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 7⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, true, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 8⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, true, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 9⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, true, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 10⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, true, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 11⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, true, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 12⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, true, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 13⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, true, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 14⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, true, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 15⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, true, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 16⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, true, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 17⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, true, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 18⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, true,
          false] : Vector Bool 20)[i]⟩
  | ⟨1, .data, 19⟩ => some ⟨256, 4, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          true] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 0⟩ => some ⟨1024, 8, 64, fun i => (#v[true, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 1⟩ => some ⟨1024, 8, 64, fun i => (#v[false, true, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 2⟩ => some ⟨1024, 8, 64, fun i => (#v[false, false, true, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 3⟩ => some ⟨1024, 8, 64, fun i => (#v[false, false, false, true, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 4⟩ => some ⟨1024, 8, 64, fun i => (#v[false, false, false, false, true, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 5⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, true,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 6⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, false,
      true, false, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 7⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, true, false, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 8⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, true, false, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 9⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, true, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 10⟩ => some ⟨1024, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, true, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 11⟩ => some ⟨1024, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, true, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 12⟩ => some ⟨1024, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, true, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 13⟩ => some ⟨1024, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, true, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 14⟩ => some ⟨1024, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, true, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 15⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, true, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 16⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, true, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 17⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, true, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 18⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, true,
          false] : Vector Bool 20)[i]⟩
  | ⟨2, .unified, 19⟩ => some ⟨4096, 8, 64, fun i => (#v[false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false, false,
          true] : Vector Bool 20)[i]⟩
  | ⟨3, .unified, 0⟩ => some ⟨8192, 16, 64, fun i => (#v[true, true, true, true, true, true, true,
      true, true, true, false, false, false, false, false, false, false, false, false,
          false] : Vector Bool 20)[i]⟩
  | ⟨3, .unified, 10⟩ => some ⟨16384, 16, 64, fun i => (#v[false, false, false, false, false,
      false, false, false, false, false, true, true, true, true, true, true, true, true, true,
          true] : Vector Bool 20)[i]⟩
  | _ => none

/-- Boot physical memory map (all NonSecure PA space). -/
def memoryMap : List PhysicalMapEntry := [
  .ram ⟨2147483648, 524288⟩,
  .ram ⟨2148007936, 105775104⟩,
  .ram ⟨2253783040, 11272192⟩,
  .ram ⟨2265055232, 393216⟩,
  .ram ⟨2265448448, 17305600⟩,
  .ram ⟨2283798528, 32505856⟩,
  .ram ⟨2332557312, 50331648⟩,
  .ram ⟨2415919104, 54394880⟩,
  .ram ⟨2470445056, 482344960⟩,
  .ram ⟨3110076416, 2097152⟩,
  .ram ⟨3269459968, 314572800⟩,
  .ram ⟨3584032768, 140509184⟩,
  .ram ⟨3758096384, 131072⟩,
  .ram ⟨3758227456, 436076544⟩,
  .ram ⟨4194304000, 8192⟩,
  .ram ⟨4194312192, 94101504⟩,
  .ram ⟨4288413696, 3538944⟩,
  .ram ⟨4291952640, 6445465600⟩,
  .ram ⟨10737418240, 2743074816⟩,
  .ram ⟨13480493056, 126071799808⟩,
  .ram ⟨139552292864, 34144256⟩,
  .mmioBase .serialConsole 379584512,
  .mmioBase .interruptDistributor 109051904,
  .mmioSpan .interruptRedistributor ⟨109576192, 5242880⟩,
  .mmioSpan .interruptTranslationService ⟨109314048, 131072⟩]

end IsaWitness.Chip.GB10
