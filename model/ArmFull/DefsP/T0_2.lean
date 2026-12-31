module public import Sail set_option backward.proofsInPublic true @[expose] public section
open PreSail

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ConcurrencyInterfaceV1

namespace ArmFull

variable {real : Type} [Sail.SailReal real]
abbrev CNTSCR_Type := (BitVec 32)

abbrev CNTV_CTL_EL0_Type := (BitVec 64)

abbrev CNTV_CVAL_EL0_Type := (BitVec 64)

abbrev CNTV_TVAL_EL0_Type := (BitVec 64)

abbrev CONTEXTIDR_EL2_Type := (BitVec 64)

abbrev CPACR_EL1_Type := (BitVec 64)

abbrev CPTR_EL2_Type := (BitVec 64)

abbrev CSSELR_EL1_Type := (BitVec 64)

abbrev CTIAUTHSTATUS_Type := (BitVec 32)

abbrev CTICIDR1_Type := (BitVec 32)

abbrev CTICIDR3_Type := (BitVec 32)

abbrev CTIDEVARCH_Type := (BitVec 32)

abbrev CTIDEVID_Type := (BitVec 32)

abbrev CTIITCTRL_Type := (BitVec 32)

abbrev CTILSR_Type := (BitVec 32)

abbrev CTIPIDR1_Type := (BitVec 32)

abbrev CTIPIDR3_Type := (BitVec 32)

abbrev CTR_EL0_Type := (BitVec 64)

abbrev DACR32_EL2_Type := (BitVec 64)

abbrev DBGAUTHSTATUS_EL1_Type := (BitVec 64)

abbrev DBGBCR_EL1_Type := (BitVec 64)

abbrev DBGBVR_EL1_Type := (BitVec 64)

abbrev DBGBXVR_Type := (BitVec 32)

abbrev DBGCLAIMCLR_Type := (BitVec 32)

abbrev DBGCLAIMSET_Type := (BitVec 32)

abbrev DBGDEVID1_Type := (BitVec 32)

abbrev DBGDIDR_Type := (BitVec 32)

abbrev DBGDSCRext_Type := (BitVec 32)

abbrev DBGDTRRXext_Type := (BitVec 32)

abbrev DBGDTRTXext_Type := (BitVec 32)

abbrev DBGDTR_EL0_Type := (BitVec 64)

abbrev DBGOSECCR_Type := (BitVec 32)

abbrev DBGOSLSR_Type := (BitVec 32)

abbrev DBGPRCR_Type := (BitVec 32)

abbrev DBGVCR_Type := (BitVec 32)

abbrev DBGWCR_Type := (BitVec 32)

abbrev DBGWVR_Type := (BitVec 32)

abbrev DFSR_Type := (BitVec 32)

abbrev DISR_Type := (BitVec 32)

abbrev DSPSR_EL0_Type := (BitVec 64)

abbrev DormantCtl_Type := (BitVec 32)

abbrev EDCIDR0_Type := (BitVec 32)

abbrev EDCIDR2_Type := (BitVec 32)

abbrev EDDEVARCH_Type := (BitVec 32)

abbrev EDDEVID_Type := (BitVec 32)

abbrev EDDFR1_Type := (BitVec 64)

abbrev EDECCR_Type := (BitVec 32)

abbrev EDESR_Type := (BitVec 32)

abbrev EDITCTRL_Type := (BitVec 32)

abbrev EDLSR_Type := (BitVec 32)

abbrev EDPFR_Type := (BitVec 64)

abbrev EDPIDR1_Type := (BitVec 32)

abbrev EDPIDR3_Type := (BitVec 32)

abbrev EDPRCR_Type := (BitVec 32)

abbrev EDRCR_Type := (BitVec 32)

abbrev EDSCR_Type := (BitVec 32)

abbrev ERRIDR_EL1_Type := (BitVec 64)

abbrev ERRSELR_EL1_Type := (BitVec 64)

abbrev ERRnFR_ElemType := (BitVec 64)

abbrev ESRType := (BitVec 64)

abbrev ESR_EL2_Type := (BitVec 64)

abbrev FPCRType := (BitVec 64)

abbrev FPEXC32_EL2_Type := (BitVec 64)

abbrev FPSCR_Type := (BitVec 32)

abbrev FPSR_Type := (BitVec 64)

abbrev GCSCRE0_EL1_Type := (BitVec 64)

abbrev GCSCR_EL2_Type := (BitVec 64)

abbrev GCSPR_EL0_Type := (BitVec 64)

abbrev GCSPR_EL2_Type := (BitVec 64)

abbrev GICC_ABPR_Type := (BitVec 32)

abbrev GICC_AHPPIR_Type := (BitVec 32)

abbrev GICC_BPR_Type := (BitVec 32)

abbrev GICC_DIR_Type := (BitVec 32)

abbrev GICC_HPPIR_Type := (BitVec 32)

abbrev GICC_PMR_Type := (BitVec 32)

abbrev GICC_STATUSR_Type := (BitVec 32)

abbrev GICD_CLRSPI_SR_Type := (BitVec 32)

abbrev GICD_IIDR_Type := (BitVec 32)

abbrev GICD_SETSPI_SR_Type := (BitVec 32)

abbrev GICD_STATUSR_Type := (BitVec 32)

abbrev GICD_TYPER_Type := (BitVec 32)

abbrev GICH_ELRSR_Type := (BitVec 32)

abbrev GICH_MISR_Type := (BitVec 32)

abbrev GICH_VTR_Type := (BitVec 32)

abbrev GICM_CLRSPI_SR_Type := (BitVec 32)

abbrev GICM_SETSPI_NSR_Type := (BitVec 32)

abbrev GICM_TYPER_Type := (BitVec 32)

abbrev GICR_CTLR_Type := (BitVec 32)

abbrev GICR_INMIR0_Type := (BitVec 32)

abbrev GICR_INVLPIR_Type := (BitVec 64)

abbrev GICR_MPAMIDR_Type := (BitVec 32)

abbrev GICR_PENDBASER_Type := (BitVec 64)

abbrev GICR_SETLPIR_Type := (BitVec 64)

abbrev GICR_SYNCR_Type := (BitVec 32)

abbrev GICR_VPROPBASER_Type := (BitVec 64)

abbrev GICR_VSGIR_Type := (BitVec 32)

abbrev GICV_ABPR_Type := (BitVec 32)

abbrev GICV_AHPPIR_Type := (BitVec 32)

abbrev GICV_BPR_Type := (BitVec 32)

abbrev GICV_DIR_Type := (BitVec 32)

abbrev GICV_HPPIR_Type := (BitVec 32)

abbrev GICV_PMR_Type := (BitVec 32)

abbrev GICV_STATUSR_Type := (BitVec 32)

abbrev GITS_CREADR_Type := (BitVec 64)

abbrev GITS_CWRITER_Type := (BitVec 64)

abbrev GITS_MPAMIDR_Type := (BitVec 32)

abbrev GITS_PARTIDR_Type := (BitVec 32)

abbrev GITS_STATUSR_Type := (BitVec 32)

abbrev GMID_EL1_Type := (BitVec 64)

abbrev GPTBR_EL3_Type := (BitVec 64)

abbrev HCPTR_Type := (BitVec 32)

abbrev HCRX_EL2_Type := (BitVec 64)

abbrev HCR_Type := (BitVec 32)

abbrev HDFGRTR2_EL2_Type := (BitVec 64)

abbrev HDFGWTR2_EL2_Type := (BitVec 64)

abbrev HFGITR_EL2_Type := (BitVec 64)

abbrev HFGRTR_EL2_Type := (BitVec 64)

abbrev HFGWTR_EL2_Type := (BitVec 64)

abbrev HMAIR1_Type := (BitVec 32)

abbrev HPFAR_Type := (BitVec 32)

abbrev HSCTLR_Type := (BitVec 32)

abbrev HSTR_EL2_Type := (BitVec 64)

abbrev HTCR_Type := (BitVec 32)

abbrev HTTBR_Type := (BitVec 64)

abbrev ICC_ASGI1R_EL1_Type := (BitVec 64)

abbrev ICC_BPR0_EL1_Type := (BitVec 64)

abbrev ICC_BPR1_EL1_Type := (BitVec 64)

abbrev ICC_CTLR_EL1_Type := (BitVec 64)

abbrev ICC_CTLR_Type := (BitVec 32)

abbrev ICC_DIR_Type := (BitVec 32)

abbrev ICC_EOIR0_Type := (BitVec 32)

abbrev ICC_EOIR1_Type := (BitVec 32)

abbrev ICC_HPPIR0_Type := (BitVec 32)

abbrev ICC_HPPIR1_Type := (BitVec 32)

abbrev ICC_IAR0_EL1_Type := (BitVec 64)

abbrev ICC_IAR1_EL1_Type := (BitVec 64)

abbrev ICC_IGRPEN0_EL1_Type := (BitVec 64)

abbrev ICC_IGRPEN1_EL1_Type := (BitVec 64)

abbrev ICC_IGRPEN1_Type := (BitVec 32)

abbrev ICC_MGRPEN1_Type := (BitVec 32)

abbrev ICC_NMIAR1_EL1_Type := (BitVec 64)

abbrev ICC_PMR_Type := (BitVec 32)

abbrev ICC_RPR_Type := (BitVec 32)

abbrev ICC_SGI0R_Type := (BitVec 64)

abbrev ICC_SGI1R_Type := (BitVec 64)

abbrev ICC_SRE_EL2_Type := (BitVec 64)

abbrev ICC_SRE_Type := (BitVec 32)

abbrev ICH_AP0R_Type := (BitVec 32)

abbrev ICH_AP1R_Type := (BitVec 32)

abbrev ICH_EISR_Type := (BitVec 32)

abbrev ICH_HCR_EL2_Type := (BitVec 64)

abbrev ICH_LR_EL2_Type := (BitVec 64)

abbrev ICH_MISR_Type := (BitVec 32)

abbrev ICH_VTR_EL2_Type := (BitVec 64)

abbrev ICV_BPR0_EL1_Type := (BitVec 64)

abbrev ICV_BPR1_Type := (BitVec 32)

abbrev ICV_DIR_EL1_Type := (BitVec 64)

abbrev ICV_EOIR0_Type := (BitVec 32)

abbrev ICV_HPPIR0_EL1_Type := (BitVec 64)

abbrev ICV_HPPIR1_Type := (BitVec 32)

abbrev ICV_IAR1_EL1_Type := (BitVec 64)

abbrev ICV_IGRPEN0_Type := (BitVec 32)

abbrev ICV_NMIAR1_EL1_Type := (BitVec 64)

abbrev ICV_RPR_EL1_Type := (BitVec 64)

abbrev ID_AA64DFR1_EL1_Type := (BitVec 64)

abbrev ID_AA64ISAR2_EL1_Type := (BitVec 64)

abbrev ID_AA64MMFR2_EL1_Type := (BitVec 64)

abbrev ID_AA64PFR0_EL1_Type := (BitVec 64)

abbrev ID_AA64SMFR0_EL1_Type := (BitVec 64)

abbrev ID_DFR0_Type := (BitVec 32)

abbrev ID_ISAR0_EL1_Type := (BitVec 64)

abbrev ID_ISAR1_Type := (BitVec 32)

abbrev ID_ISAR3_EL1_Type := (BitVec 64)

abbrev ID_ISAR4_Type := (BitVec 32)

abbrev ID_ISAR6_EL1_Type := (BitVec 64)

abbrev ID_MMFR0_Type := (BitVec 32)

abbrev ID_MMFR2_EL1_Type := (BitVec 64)

abbrev ID_MMFR3_Type := (BitVec 32)

abbrev ID_MMFR5_EL1_Type := (BitVec 64)

abbrev ID_PFR0_Type := (BitVec 32)

abbrev ID_PFR2_EL1_Type := (BitVec 64)

abbrev IFSR_Type := (BitVec 32)

abbrev LORC_EL1_Type := (BitVec 64)

abbrev LORN_EL1_Type := (BitVec 64)

abbrev MAIR1_Type := (BitVec 32)

abbrev MAIR2_EL3_Type := (BitVec 64)

abbrev MAIR_EL2_Type := (BitVec 64)

abbrev MDCCSR_EL0_Type := (BitVec 64)

abbrev MDRAR_EL1_Type := (BitVec 64)

abbrev MECIDR_EL2_Type := (BitVec 64)

abbrev MECID_P0_EL2_Type := (BitVec 64)

abbrev MFAR_EL3_Type := (BitVec 64)

abbrev MPAM0_EL1_Type := (BitVec 64)

abbrev MPAM3_EL3_Type := (BitVec 64)

abbrev MPAMSM_EL1_Type := (BitVec 64)

abbrev MPAMVPM2_EL2_Type := (BitVec 64)

abbrev MPAMVPM5_EL2_Type := (BitVec 64)

abbrev MPAMVPMV_EL2_Type := (BitVec 64)

abbrev MVBAR_Type := (BitVec 32)

abbrev MVFR1_EL1_Type := (BitVec 64)

abbrev MVFR2_Type := (BitVec 32)

abbrev OSDLR_EL1_Type := (BitVec 64)

abbrev OSLSR_EL1_Type := (BitVec 64)

abbrev PFAR_EL1_Type := (BitVec 64)

abbrev PIRE0_EL2_Type := (BitVec 64)

abbrev PIR_EL3_Type := (BitVec 64)

abbrev PMBLIMITR_EL1_Type := (BitVec 64)

abbrev PMCCFILTR_EL0_Type := (BitVec 64)

abbrev PMCCNTR_Type := (BitVec 64)

abbrev PMCEID0_Type := (BitVec 32)

abbrev PMCEID2_Type := (BitVec 32)

abbrev PMCGCR0_Type := (BitVec 32)

abbrev PMCIDR2_Type := (BitVec 32)

abbrev PMCNTENCLR_Type := (BitVec 32)

abbrev PMCNTEN_Type := (BitVec 64)

abbrev PMDEVID_Type := (BitVec 32)

abbrev PMEVCNTSVR_EL1_Type := (BitVec 64)

abbrev PMIAR_EL1_Type := (BitVec 64)

abbrev PMICNTSVR_EL1_Type := (BitVec 64)

abbrev PMINTENCLR_Type := (BitVec 32)

abbrev PMINTEN_Type := (BitVec 64)

abbrev PMLSR_Type := (BitVec 32)

abbrev PMOVSCLR_EL0_Type := (BitVec 64)

abbrev PMOVSSET_Type := (BitVec 32)

abbrev PMPCSR_Type := (BitVec 64)

abbrev PMPIDR2_Type := (BitVec 32)

abbrev PMSCR_EL1_Type := (BitVec 64)

abbrev PMSELR_EL0_Type := (BitVec 64)

abbrev PMSFCR_EL1_Type := (BitVec 64)

abbrev PMSIRR_EL1_Type := (BitVec 64)

abbrev PMSSCR_EL1_Type := (BitVec 64)

abbrev PMUACR_EL1_Type := (BitVec 64)

abbrev PMVCIDSR_Type := (BitVec 64)

abbrev PMZR_EL0_Type := (BitVec 64)

abbrev POR_EL2_Type := (BitVec 64)

abbrev RCWMASK_EL1_Type := (BitVec 128)

abbrev RMR_EL1_Type := (BitVec 64)

abbrev RMR_Type := (BitVec 32)

abbrev RVBAR_EL1_Type := (BitVec 64)

abbrev S1PIRType := (BitVec 64)

abbrev S2PIR_EL2_Type := (BitVec 64)

abbrev SCR_EL3_Type := (BitVec 64)

abbrev SCTLR2_EL2_Type := (BitVec 64)

abbrev SCTLR_EL1_Type := (BitVec 64)

abbrev SCTLR_Type := (BitVec 32)

abbrev SDER32_EL3_Type := (BitVec 64)

abbrev SMCR_EL2_Type := (BitVec 64)

abbrev SMPRIMAP_EL2_Type := (BitVec 64)

abbrev SPMACCESSR_EL2_Type := (BitVec 64)

abbrev SPSR_EL1_Type := (BitVec 64)

abbrev SPSR_abt_Type := (BitVec 64)

abbrev SPSR_irq_Type := (BitVec 64)

abbrev SPSR_und_Type := (BitVec 64)

abbrev TCR_EL1_Type := (BitVec 64)

abbrev TFSRE0_EL1_Type := (BitVec 64)

abbrev TFSR_EL3_Type := (BitVec 64)

abbrev TRFCR_EL2_Type := (BitVec 64)

abbrev TTBCR_Type := (BitVec 32)

abbrev TTBR0_EL3_Type := (BitVec 64)

abbrev TTBR1_EL2_Type := (BitVec 128)

abbrev VDISR_EL2_Type := (BitVec 64)

abbrev VMECID_P_EL2_Type := (BitVec 64)

abbrev VNCR_EL2_Type := (BitVec 64)

abbrev VSESR_EL2_Type := (BitVec 64)

abbrev VTCR_EL2_Type := (BitVec 64)

abbrev VTTBR_Type := (BitVec 64)

abbrev ZCR_EL3_Type := (BitVec 64)

abbrev MAX_VL  : Int := 2048

abbrev DLR_EL0_Type := (BitVec 64)

abbrev SP_EL2_Type := (BitVec 64)

abbrev FAR_EL3_Type := (BitVec 64)

abbrev VBAR_EL1_Type := (BitVec 64)

abbrev HDFAR_Type := (BitVec 32)

abbrev DFAR_Type := (BitVec 32)

abbrev APIBKeyHi_EL1_Type := (BitVec 64)

abbrev APDBKeyHi_EL1_Type := (BitVec 64)

abbrev EDWAR_Type := (BitVec 64)

abbrev DBGDSAR_Type := (BitVec 64)

abbrev JIDR_Type := (BitVec 32)

abbrev ID_AFR0_Type := (BitVec 32)

abbrev HFGITR2_EL2_Type := (BitVec 64)

abbrev OSDTRTX_EL1_Type := (BitVec 64)

abbrev AIDR_EL1_Type := (BitVec 64)

abbrev TPIDR_EL1_Type := (BitVec 64)

abbrev ICV_AP0R_EL1_Type := (BitVec 64)

abbrev SCXTNUM_EL2_Type := (BitVec 64)

abbrev AMAIR_EL3_Type := (BitVec 64)

abbrev SCXTNUM_EL0_Type := (BitVec 64)

abbrev HACR_EL2_Type := (BitVec 64)

abbrev AMAIR2_EL1_Type := (BitVec 64)

abbrev ERXADDR_EL1_Type := (BitVec 64)

abbrev ERXMISC1_EL1_Type := (BitVec 64)

abbrev ERXMISC3_EL1_Type := (BitVec 64)

abbrev HACR_Type := (BitVec 32)

abbrev TPIDRURW_Type := (BitVec 32)

abbrev TPIDRURO_Type := (BitVec 32)

abbrev HAMAIR0_Type := (BitVec 32)

abbrev ACTLR2_Type := (BitVec 32)

abbrev TPIDRPRW_Type := (BitVec 32)

abbrev ERXMISC2_Type := (BitVec 32)

abbrev ERXMISC5_Type := (BitVec 32)

abbrev ERXMISC6_Type := (BitVec 32)

abbrev ERXMISC3_Type := (BitVec 32)

/-- Register bank of type `Bool` (331 registers). -/
inductive Bank_Bool : Type where
  | __has_spe_pseudo_cycles
  | __mops_forward_copy
  | __trickbox_enabled
  | __ignore_rvbar_in_aarch32
  | __unpred_tsize_aborts
  | __syncAbortOnDeviceWrite
  | __syncAbortOnWriteNormNonCache
  | __syncAbortOnWriteNormCache
  | __syncAbortOnTTWNonCache
  | __syncAbortOnTTWCache
  | __syncAbortOnPrefetch
  | __syncAbortOnSoWrite
  | __syncAbortOnSoRead
  | __syncAbortOnDeviceRead
  | __syncAbortOnReadNormNonCache
  | __syncAbortOnReadNormCache
  | __mpam_has_altsp
  | __tlb_enabled
  | __mpam_has_hcr
  | C47_IMPDEF_TRANSACTIONAL_SYSREG_ACCESS
  | C40_IMPDEF_BOOL_9
  | C40_IMPDEF_BOOL_6
  | C40_IMPDEF_BOOL_5
  | C40_IMPDEF_BOOL_4
  | C40_IMPDEF_BOOL_3
  | C40_IMPDEF_BOOL_2
  | C40_IMPDEF_BOOL_11
  | C40_IMPDEF_BOOL_1
  | C40_IMPDEF_BOOL_0
  | __sme_only
  | __setg_mops_option_a_supported
  | __set_mops_option_a_supported
  | __isb_is_branch
  | __has_sme_priority_control
  | __feat_rpres
  | __empam_tidr_implemented
  | __empam_sdeflt_implemented
  | __empam_force_ns_implemented
  | __empam_force_ns_RAO
  | __cpyf_mops_option_a_supported
  | __cpy_mops_option_a_supported
  | __apply_effective_shareability
  | __highest_el_aarch32
  | __ExclusiveMonitorSet
  | __InstructionStep
  | __last_branch_valid
  | __SPE_LFSR_initialized
  | SPESampleTimestampValid
  | SPESampleSubclassValid
  | SPESampleDataSourceValid
  | SPESamplePreviousBranchAddressValid
  | SPESampleInstIsNV2
  | SPESampleContextEL2Valid
  | SPESampleContextEL1Valid
  | SPESampleInFlight
  | InGuardedPage
  | IsWFEsleep
  | IsWFIsleep
  | v9Ap4_IMPLEMENTED
  | v9Ap3_IMPLEMENTED
  | v9Ap2_IMPLEMENTED
  | v9Ap1_IMPLEMENTED
  | v9Ap0_IMPLEMENTED
  | v8Ap9_IMPLEMENTED
  | v8Ap8_IMPLEMENTED
  | v8Ap7_IMPLEMENTED
  | v8Ap6_IMPLEMENTED
  | v8Ap5_IMPLEMENTED
  | v8Ap4_IMPLEMENTED
  | v8Ap3_IMPLEMENTED
  | v8Ap2_IMPLEMENTED
  | v8Ap1_IMPLEMENTED
  | v8Ap0_IMPLEMENTED
  | FEAT_TRBE_MPAM_IMPLEMENTED
  | FEAT_TRBE_EXT_IMPLEMENTED
  | FEAT_SYSREG128_IMPLEMENTED
  | FEAT_SYSINSTR128_IMPLEMENTED
  | FEAT_SVE_B16B16_IMPLEMENTED
  | FEAT_SVE2p1_IMPLEMENTED
  | FEAT_SME_F16F16_IMPLEMENTED
  | FEAT_SME2p1_IMPLEMENTED
  | FEAT_SEBEP_IMPLEMENTED
  | FEAT_LVA3_IMPLEMENTED
  | FEAT_LSE128_IMPLEMENTED
  | FEAT_ITE_IMPLEMENTED
  | FEAT_GCS_IMPLEMENTED
  | FEAT_ETEv1p3_IMPLEMENTED
  | FEAT_EBEP_IMPLEMENTED
  | FEAT_D128_IMPLEMENTED
  | FEAT_CHK_IMPLEMENTED
  | FEAT_ABLE_IMPLEMENTED
  | FEAT_SME2_IMPLEMENTED
  | FEAT_MEC_IMPLEMENTED
  | FEAT_BRBEv1p1_IMPLEMENTED
  | FEAT_SME_I16I64_IMPLEMENTED
  | FEAT_SME_FA64_IMPLEMENTED
  | FEAT_SME_F64F64_IMPLEMENTED
  | FEAT_SME_IMPLEMENTED
  | FEAT_RME_IMPLEMENTED
  | FEAT_ETEv1p2_IMPLEMENTED
  | FEAT_BRBE_IMPLEMENTED
  | FEAT_ETEv1p1_IMPLEMENTED
  | FEAT_TRBE_IMPLEMENTED
  | FEAT_TME_IMPLEMENTED
  | FEAT_SVE_SM4_IMPLEMENTED
  | FEAT_SVE_SHA3_IMPLEMENTED
  | FEAT_SVE_PMULL128_IMPLEMENTED
  | FEAT_SVE_BitPerm_IMPLEMENTED
  | FEAT_SVE_AES_IMPLEMENTED
  | FEAT_SVE2_IMPLEMENTED
  | FEAT_ETE_IMPLEMENTED
  | FEAT_DoPD_IMPLEMENTED
  | FEAT_THE_IMPLEMENTED
  | FEAT_SPMU_IMPLEMENTED
  | FEAT_SPEv1p4_IMPLEMENTED
  | FEAT_SPE_FDS_IMPLEMENTED
  | FEAT_SPE_CRR_IMPLEMENTED
  | FEAT_SPECRES2_IMPLEMENTED
  | FEAT_S2POE_IMPLEMENTED
  | FEAT_S2PIE_IMPLEMENTED
  | FEAT_S1POE_IMPLEMENTED
  | FEAT_S1PIE_IMPLEMENTED
  | FEAT_RPRFM_IMPLEMENTED
  | FEAT_RASv2_IMPLEMENTED
  | FEAT_RASSAv2_IMPLEMENTED
  | FEAT_PRFMSLC_IMPLEMENTED
  | FEAT_PMUv3p9_IMPLEMENTED
  | FEAT_PMUv3_SS_IMPLEMENTED
  | FEAT_PMUv3_ICNTR_IMPLEMENTED
  | FEAT_PMUv3_EDGE_IMPLEMENTED
  | FEAT_PFAR_IMPLEMENTED
  | FEAT_PCSRv8p9_IMPLEMENTED
  | FEAT_MTE_TAGGED_FAR_IMPLEMENTED
  | FEAT_MTE_STORE_ONLY_IMPLEMENTED
  | FEAT_MTE_PERM_IMPLEMENTED
  | FEAT_MTE_NO_ADDRESS_TAGS_IMPLEMENTED
  | FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED
  | FEAT_MTE_ASYNC_IMPLEMENTED
  | FEAT_MTE_ASYM_FAULT_IMPLEMENTED
  | FEAT_MTE4_IMPLEMENTED
  | FEAT_LRCPC3_IMPLEMENTED
  | FEAT_HAFT_IMPLEMENTED
  | FEAT_FGT2_IMPLEMENTED
  | FEAT_ECBHB_IMPLEMENTED
  | FEAT_DoubleFault2_IMPLEMENTED
  | FEAT_Debugv8p9_IMPLEMENTED
  | FEAT_CSSC_IMPLEMENTED
  | FEAT_CLRBHB_IMPLEMENTED
  | FEAT_ANERR_IMPLEMENTED
  | FEAT_AIE_IMPLEMENTED
  | FEAT_ADERR_IMPLEMENTED
  | FEAT_TIDCP1_IMPLEMENTED
  | FEAT_TCR2_IMPLEMENTED
  | FEAT_SPEv1p3_IMPLEMENTED
  | FEAT_SCTLR2_IMPLEMENTED
  | FEAT_PMUv3p8_IMPLEMENTED
  | FEAT_PMUv3_TH_IMPLEMENTED
  | FEAT_PMUv3_EXT64_IMPLEMENTED
  | FEAT_NMI_IMPLEMENTED
  | FEAT_MOPS_IMPLEMENTED
  | FEAT_HBC_IMPLEMENTED
  | FEAT_GICv3_NMI_IMPLEMENTED
  | FEAT_Debugv8p8_IMPLEMENTED
  | FEAT_CMOW_IMPLEMENTED
  | FEAT_XS_IMPLEMENTED
  | FEAT_WFxT_IMPLEMENTED
  | FEAT_SPEv1p2_IMPLEMENTED
  | FEAT_RPRES_IMPLEMENTED
  | FEAT_PMUv3p7_IMPLEMENTED
  | FEAT_PAN3_IMPLEMENTED
  | FEAT_MTE3_IMPLEMENTED
  | FEAT_LS64_V_IMPLEMENTED
  | FEAT_LS64_ACCDATA_IMPLEMENTED
  | FEAT_LS64_IMPLEMENTED
  | FEAT_LPA2_IMPLEMENTED
  | FEAT_HCX_IMPLEMENTED
  | FEAT_EBF16_IMPLEMENTED
  | FEAT_AFP_IMPLEMENTED
  | FEAT_TWED_IMPLEMENTED
  | FEAT_PAuth2_IMPLEMENTED
  | FEAT_MTPMU_IMPLEMENTED
  | FEAT_MPAMv1p1_IMPLEMENTED
  | FEAT_MPAMv0p1_IMPLEMENTED
  | FEAT_HPMN0_IMPLEMENTED
  | FEAT_FGT_IMPLEMENTED
  | FEAT_ECV_IMPLEMENTED
  | FEAT_DGH_IMPLEMENTED
  | FEAT_BF16_IMPLEMENTED
  | FEAT_AMUv1p1_IMPLEMENTED
  | FEAT_SSBS2_IMPLEMENTED
  | FEAT_SSBS_IMPLEMENTED
  | FEAT_SPECRES_IMPLEMENTED
  | FEAT_SB_IMPLEMENTED
  | FEAT_RNG_TRAP_IMPLEMENTED
  | FEAT_RNG_IMPLEMENTED
  | FEAT_PMUv3p5_IMPLEMENTED
  | FEAT_MTE2_IMPLEMENTED
  | FEAT_MTE_IMPLEMENTED
  | FEAT_GTG_IMPLEMENTED
  | FEAT_FlagM2_IMPLEMENTED
  | FEAT_FRINTTS_IMPLEMENTED
  | FEAT_ExS_IMPLEMENTED
  | FEAT_EVT_IMPLEMENTED
  | FEAT_E0PD_IMPLEMENTED
  | FEAT_DPB2_IMPLEMENTED
  | FEAT_CSV3_IMPLEMENTED
  | FEAT_CSV2_IMPLEMENTED
  | FEAT_BTI_IMPLEMENTED
  | FEAT_TTST_IMPLEMENTED
  | FEAT_TTL_IMPLEMENTED
  | FEAT_TRF_IMPLEMENTED
  | FEAT_TLBIRANGE_IMPLEMENTED
  | FEAT_TLBIOS_IMPLEMENTED
  | FEAT_SEL2_IMPLEMENTED
  | FEAT_S2FWB_IMPLEMENTED
  | FEAT_RASv1p1_IMPLEMENTED
  | FEAT_RASSAv1p1_IMPLEMENTED
  | FEAT_PMUv3p4_IMPLEMENTED
  | FEAT_NV2_IMPLEMENTED
  | FEAT_LSE2_IMPLEMENTED
  | FEAT_LRCPC2_IMPLEMENTED
  | FEAT_IDST_IMPLEMENTED
  | FEAT_FlagM_IMPLEMENTED
  | FEAT_FHM_IMPLEMENTED
  | FEAT_DoubleFault_IMPLEMENTED
  | FEAT_DotProd_IMPLEMENTED
  | FEAT_Debugv8p4_IMPLEMENTED
  | FEAT_DIT_IMPLEMENTED
  | FEAT_CNTSC_IMPLEMENTED
  | FEAT_BBM_IMPLEMENTED
  | FEAT_AMUv1_IMPLEMENTED
  | FEAT_SPEv1p1_IMPLEMENTED
  | FEAT_PAuth_IMPLEMENTED
  | FEAT_PACQARMA5_IMPLEMENTED
  | FEAT_PACQARMA3_IMPLEMENTED
  | FEAT_PACIMP_IMPLEMENTED
  | FEAT_NV_IMPLEMENTED
  | FEAT_LRCPC_IMPLEMENTED
  | FEAT_JSCVT_IMPLEMENTED
  | FEAT_FPACCOMBINE_IMPLEMENTED
  | FEAT_FPAC_IMPLEMENTED
  | FEAT_FCMA_IMPLEMENTED
  | FEAT_EPAC_IMPLEMENTED
  | FEAT_CONSTPACFIELD_IMPLEMENTED
  | FEAT_CCIDX_IMPLEMENTED
  | FEAT_XNX_IMPLEMENTED
  | FEAT_VPIPT_IMPLEMENTED
  | FEAT_UAO_IMPLEMENTED
  | FEAT_TTCNP_IMPLEMENTED
  | FEAT_SVE_IMPLEMENTED
  | FEAT_SPE_IMPLEMENTED
  | FEAT_SM4_IMPLEMENTED
  | FEAT_SM3_IMPLEMENTED
  | FEAT_SHA512_IMPLEMENTED
  | FEAT_SHA3_IMPLEMENTED
  | FEAT_RAS_IMPLEMENTED
  | FEAT_PCSRv8p2_IMPLEMENTED
  | FEAT_PAN2_IMPLEMENTED
  | FEAT_MPAM_IMPLEMENTED
  | FEAT_LVA_IMPLEMENTED
  | FEAT_LSMAOC_IMPLEMENTED
  | FEAT_LPA_IMPLEMENTED
  | FEAT_IESB_IMPLEMENTED
  | FEAT_I8MM_IMPLEMENTED
  | FEAT_HPDS2_IMPLEMENTED
  | FEAT_FP16_IMPLEMENTED
  | FEAT_F64MM_IMPLEMENTED
  | FEAT_F32MM_IMPLEMENTED
  | FEAT_EDHSR_IMPLEMENTED
  | FEAT_Debugv8p2_IMPLEMENTED
  | FEAT_DPB_IMPLEMENTED
  | FEAT_ASMv8p2_IMPLEMENTED
  | FEAT_AA32I8MM_IMPLEMENTED
  | FEAT_AA32HPD_IMPLEMENTED
  | FEAT_AA32BF16_IMPLEMENTED
  | FEAT_VMID16_IMPLEMENTED
  | FEAT_VHE_IMPLEMENTED
  | FEAT_RDM_IMPLEMENTED
  | FEAT_PMUv3p1_IMPLEMENTED
  | FEAT_PAN_IMPLEMENTED
  | FEAT_LSE_IMPLEMENTED
  | FEAT_LOR_IMPLEMENTED
  | FEAT_HPDS_IMPLEMENTED
  | FEAT_HAFDBS_IMPLEMENTED
  | FEAT_Debugv8p1_IMPLEMENTED
  | FEAT_CRC32_IMPLEMENTED
  | FEAT_nTLBPA_IMPLEMENTED
  | FEAT_TRC_SR_IMPLEMENTED
  | FEAT_TRC_EXT_IMPLEMENTED
  | FEAT_SHA256_IMPLEMENTED
  | FEAT_SHA1_IMPLEMENTED
  | FEAT_PMUv3_EXT32_IMPLEMENTED
  | FEAT_PMUv3_EXT_IMPLEMENTED
  | FEAT_PMUv3_IMPLEMENTED
  | FEAT_PMULL_IMPLEMENTED
  | FEAT_PCSRv8_IMPLEMENTED
  | FEAT_IVIPT_IMPLEMENTED
  | FEAT_GICv4p1_IMPLEMENTED
  | FEAT_GICv4_IMPLEMENTED
  | FEAT_GICv3p1_IMPLEMENTED
  | FEAT_GICv3_TDIR_IMPLEMENTED
  | FEAT_GICv3_LEGACY_IMPLEMENTED
  | FEAT_GICv3_IMPLEMENTED
  | FEAT_FP_IMPLEMENTED
  | FEAT_ETS2_IMPLEMENTED
  | FEAT_ETMv4p6_IMPLEMENTED
  | FEAT_ETMv4p5_IMPLEMENTED
  | FEAT_ETMv4p4_IMPLEMENTED
  | FEAT_ETMv4p3_IMPLEMENTED
  | FEAT_ETMv4p2_IMPLEMENTED
  | FEAT_ETMv4p1_IMPLEMENTED
  | FEAT_ETMv4_IMPLEMENTED
  | FEAT_DoubleLock_IMPLEMENTED
  | FEAT_CSV2_3_IMPLEMENTED
  | FEAT_CSV2_2_IMPLEMENTED
  | FEAT_CSV2_1p2_IMPLEMENTED
  | FEAT_CSV2_1p1_IMPLEMENTED
  | FEAT_AdvSIMD_IMPLEMENTED
  | FEAT_AES_IMPLEMENTED
  | FEAT_EL3_IMPLEMENTED
  | FEAT_EL2_IMPLEMENTED
  | FEAT_EL1_IMPLEMENTED
  | FEAT_EL0_IMPLEMENTED
  | FEAT_AA64EL3_IMPLEMENTED
  | FEAT_AA64EL2_IMPLEMENTED
  | FEAT_AA64EL1_IMPLEMENTED
  | FEAT_AA64EL0_IMPLEMENTED
  | FEAT_AA32EL3_IMPLEMENTED
  | FEAT_AA32EL2_IMPLEMENTED
  | FEAT_AA32EL1_IMPLEMENTED
  | FEAT_AA32EL0_IMPLEMENTED
  deriving DecidableEq

