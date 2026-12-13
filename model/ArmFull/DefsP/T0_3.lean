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
abbrev bit := (BitVec 1)

abbrev bits k_n := (BitVec k_n)

/-- Type quantifiers: k_a : Type -/
inductive option (k_a : Type) where
  | Some (_ : k_a)
  | None (_ : Unit)
  deriving Inhabited, BEq
  open option

inductive signal where | LOW | HIGH
  deriving BEq, Inhabited
  open signal

inductive exception where
  | Error_Undefined (_ : Unit)
  | Error_See (_ : String)
  | Error_ImplementationDefined (_ : String)
  | Error_ReservedEncoding (_ : Unit)
  | Error_ExceptionTaken (_ : Unit)
  | Error_Unpredictable (_ : Unit)
  | Error_ConstrainedUnpredictable (_ : Unit)
  | Error_SError (_ : Bool)
  deriving Inhabited, BEq
  open exception

abbrev is_VL (k_vl : Int) : Bool := List.elem k_vl [128, 256, 512, 1024, 2048]

abbrev is_PL (k_pl : Int) : Bool := List.elem k_pl [16, 32, 64, 128, 256]

abbrev vector_length := Int

abbrev predicate_length := Int

abbrev Configuration_Type := (BitVec 32)

abbrev ACCDATA_EL1_Type := (BitVec 64)

abbrev AMCFGR_EL0_Type := (BitVec 64)

abbrev AMCFGR_Type := (BitVec 32)

abbrev AMCG1IDR_EL0_Type := (BitVec 64)

abbrev AMCGCR_EL0_Type := (BitVec 64)

abbrev AMCGCR_Type := (BitVec 32)

abbrev AMCIDR0_Type := (BitVec 32)

abbrev AMCIDR1_Type := (BitVec 32)

abbrev AMCIDR2_Type := (BitVec 32)

abbrev AMCIDR3_Type := (BitVec 32)

abbrev AMCNTENCLR0_EL0_Type := (BitVec 64)

abbrev AMCNTENCLR0_Type := (BitVec 32)

abbrev AMCNTENCLR1_EL0_Type := (BitVec 64)

abbrev AMCNTENCLR1_Type := (BitVec 32)

abbrev AMCNTENSET0_EL0_Type := (BitVec 64)

abbrev AMCNTENSET0_Type := (BitVec 32)

abbrev AMCNTENSET1_EL0_Type := (BitVec 64)

abbrev AMCNTENSET1_Type := (BitVec 32)

abbrev AMCR_EL0_Type := (BitVec 64)

abbrev AMCR_Type := (BitVec 32)

abbrev AMDEVARCH_Type := (BitVec 32)

abbrev AMDEVTYPE_Type := (BitVec 32)

abbrev AMEVCNTR0_EL0_Type := (BitVec 64)

abbrev AMEVCNTR0_Type := (BitVec 64)

abbrev AMEVCNTR1_EL0_Type := (BitVec 64)

abbrev AMEVCNTR1_Type := (BitVec 64)

abbrev AMEVTYPER0_EL0_Type := (BitVec 64)

abbrev AMEVTYPER0_Type := (BitVec 32)

abbrev AMEVTYPER1_EL0_Type := (BitVec 64)

abbrev AMEVTYPER1_Type := (BitVec 32)

abbrev AMIIDR_Type := (BitVec 32)

abbrev AMPIDR0_Type := (BitVec 32)

abbrev AMPIDR1_Type := (BitVec 32)

abbrev AMPIDR2_Type := (BitVec 32)

abbrev AMPIDR3_Type := (BitVec 32)

abbrev AMPIDR4_Type := (BitVec 32)

abbrev AMUSERENR_EL0_Type := (BitVec 64)

abbrev AMUSERENR_Type := (BitVec 32)

abbrev BRBCR_EL1_Type := (BitVec 64)

abbrev BRBCR_EL2_Type := (BitVec 64)

abbrev BRBFCR_EL1_Type := (BitVec 64)

abbrev BRBIDR0_EL1_Type := (BitVec 64)

abbrev BRBINFINJ_EL1_Type := (BitVec 64)

abbrev BRBINFType := (BitVec 64)

abbrev BRBINF_EL1_Type := (BitVec 64)

abbrev BRBSRCINJ_EL1_Type := (BitVec 64)

abbrev BRBSRCType := (BitVec 64)

abbrev BRBSRC_EL1_Type := (BitVec 64)

abbrev BRBTGTINJ_EL1_Type := (BitVec 64)

abbrev BRBTGTType := (BitVec 64)

abbrev BRBTGT_EL1_Type := (BitVec 64)

abbrev BRBTS_EL1_Type := (BitVec 64)

abbrev CCSIDR2_EL1_Type := (BitVec 64)

abbrev CCSIDR2_Type := (BitVec 32)

abbrev CCSIDR_EL1_Type := (BitVec 64)

abbrev CCSIDR_Type := (BitVec 32)

abbrev CLIDR_EL1_Type := (BitVec 64)

abbrev CLIDR_Type := (BitVec 32)

abbrev CNTCR_Type := (BitVec 32)

abbrev CNTEL0ACR_Type := (BitVec 32)

abbrev CNTFID0_Type := (BitVec 32)

abbrev CNTHCTL_EL2_Type := (BitVec 64)

abbrev CNTHCTL_Type := (BitVec 32)

abbrev CNTHPS_CTL_EL2_Type := (BitVec 64)

abbrev CNTHPS_CTL_Type := (BitVec 32)

abbrev CNTHPS_CVAL_EL2_Type := (BitVec 64)

abbrev CNTHPS_TVAL_EL2_Type := (BitVec 64)

abbrev CNTHP_CTL_EL2_Type := (BitVec 64)

abbrev CNTHP_CTL_Type := (BitVec 32)

abbrev CNTHP_CVAL_EL2_Type := (BitVec 64)

abbrev CNTHP_CVAL_Type := (BitVec 64)

abbrev CNTHP_TVAL_EL2_Type := (BitVec 64)

abbrev CNTHVS_CTL_EL2_Type := (BitVec 64)

abbrev CNTHVS_CTL_Type := (BitVec 32)

abbrev CNTHVS_CVAL_EL2_Type := (BitVec 64)

abbrev CNTHVS_TVAL_EL2_Type := (BitVec 64)

abbrev CNTHV_CTL_EL2_Type := (BitVec 64)

abbrev CNTHV_CTL_Type := (BitVec 32)

abbrev CNTHV_CVAL_EL2_Type := (BitVec 64)

abbrev CNTHV_TVAL_EL2_Type := (BitVec 64)

abbrev CNTID_Type := (BitVec 32)

abbrev CNTKCTL_EL1_Type := (BitVec 64)

abbrev CNTKCTL_Type := (BitVec 32)

abbrev CNTNSAR_Type := (BitVec 32)

abbrev CNTPS_CTL_EL1_Type := (BitVec 64)

abbrev CNTPS_CVAL_EL1_Type := (BitVec 64)

abbrev CNTPS_TVAL_EL1_Type := (BitVec 64)

abbrev CNTP_CTL_EL0_Type := (BitVec 64)

abbrev CNTP_CTL_Type := (BitVec 32)

abbrev CNTP_CVAL_EL0_Type := (BitVec 64)

abbrev CNTP_CVAL_Type := (BitVec 64)

abbrev CNTP_TVAL_EL0_Type := (BitVec 64)

abbrev CNTSCR_Type := (BitVec 32)

abbrev CNTSR_Type := (BitVec 32)

abbrev CNTV_CTL_EL0_Type := (BitVec 64)

abbrev CNTV_CTL_Type := (BitVec 32)

abbrev CNTV_CVAL_EL0_Type := (BitVec 64)

abbrev CNTV_CVAL_Type := (BitVec 64)

abbrev CNTV_TVAL_EL0_Type := (BitVec 64)

abbrev CONTEXTIDR_EL1_Type := (BitVec 64)

abbrev CONTEXTIDR_Type := (BitVec 32)

abbrev CPACR_Type := (BitVec 32)

abbrev CPTR_EL3_Type := (BitVec 64)

abbrev CSSELR_Type := (BitVec 32)

abbrev CTICIDR0_Type := (BitVec 32)

abbrev CTICIDR2_Type := (BitVec 32)

abbrev CTICONTROL_Type := (BitVec 32)

abbrev CTIDEVCTL_Type := (BitVec 32)

abbrev CTIDEVTYPE_Type := (BitVec 32)

abbrev CTILAR_Type := (BitVec 32)

abbrev CTIPIDR0_Type := (BitVec 32)

abbrev CTIPIDR2_Type := (BitVec 32)

abbrev CTIPIDR4_Type := (BitVec 32)

abbrev CTR_Type := (BitVec 32)

abbrev DACR_Type := (BitVec 32)

abbrev DBGAUTHSTATUS_Type := (BitVec 32)

abbrev DBGBCR_Type := (BitVec 32)

abbrev DBGBVR_Type := (BitVec 32)

abbrev DBGCLAIMCLR_EL1_Type := (BitVec 64)

abbrev DBGCLAIMSET_EL1_Type := (BitVec 64)

abbrev DBGDCCINT_Type := (BitVec 32)

abbrev DBGDEVID_Type := (BitVec 32)

abbrev DBGDRAR_Type := (BitVec 64)

abbrev DBGDSCRint_Type := (BitVec 32)

abbrev DBGDTRRXint_Type := (BitVec 32)

abbrev DBGDTRTXint_Type := (BitVec 32)

abbrev DBGOSDLR_Type := (BitVec 32)

abbrev DBGOSLAR_Type := (BitVec 32)

abbrev DBGPRCR_EL1_Type := (BitVec 64)

abbrev DBGVCR32_EL2_Type := (BitVec 64)

abbrev DBGWCR_EL1_Type := (BitVec 64)

abbrev DBGWVR_EL1_Type := (BitVec 64)

abbrev DCZID_EL0_Type := (BitVec 64)

abbrev DISR_EL1_Type := (BitVec 64)

abbrev DSPSR2_Type := (BitVec 32)

abbrev DSPSR_Type := (BitVec 32)

abbrev EDAA32PFR_Type := (BitVec 64)

abbrev EDCIDR1_Type := (BitVec 32)

abbrev EDCIDR3_Type := (BitVec 32)

abbrev EDDEVID1_Type := (BitVec 32)

abbrev EDDEVTYPE_Type := (BitVec 32)

abbrev EDDFR_Type := (BitVec 64)

abbrev EDECR_Type := (BitVec 32)

abbrev EDHSR_Type := (BitVec 64)

abbrev EDLAR_Type := (BitVec 32)

abbrev EDPCSR_Type := (BitVec 64)

abbrev EDPIDR0_Type := (BitVec 32)

abbrev EDPIDR2_Type := (BitVec 32)

abbrev EDPIDR4_Type := (BitVec 32)

abbrev EDPRSR_Type := (BitVec 32)

abbrev EDSCR2_Type := (BitVec 32)

abbrev EDVIDSR_Type := (BitVec 32)

abbrev ERRIDR_Type := (BitVec 32)

abbrev ERRSELR_Type := (BitVec 32)

abbrev ERXGSR_EL1_Type := (BitVec 64)

abbrev ESR_EL1_Type := (BitVec 64)

abbrev ESR_EL3_Type := (BitVec 64)

abbrev FPCR_Type := (BitVec 64)

abbrev FPEXC_Type := (BitVec 32)

abbrev FPSID_Type := (BitVec 32)

abbrev GCR_EL1_Type := (BitVec 64)

abbrev GCSCR_EL1_Type := (BitVec 64)

abbrev GCSCR_EL3_Type := (BitVec 64)

abbrev GCSPR_EL1_Type := (BitVec 64)

abbrev GCSPR_EL3_Type := (BitVec 64)

abbrev GICC_AEOIR_Type := (BitVec 32)

abbrev GICC_AIAR_Type := (BitVec 32)

abbrev GICC_CTLR_Type := (BitVec 32)

abbrev GICC_EOIR_Type := (BitVec 32)

abbrev GICC_IAR_Type := (BitVec 32)

abbrev GICC_RPR_Type := (BitVec 32)

abbrev GICD_CLRSPI_NSR_Type := (BitVec 32)

abbrev GICD_CTLR_Type := (BitVec 32)

abbrev GICD_SETSPI_NSR_Type := (BitVec 32)

abbrev GICD_SGIR_Type := (BitVec 32)

abbrev GICD_TYPER2_Type := (BitVec 32)

abbrev GICH_EISR_Type := (BitVec 32)

abbrev GICH_HCR_Type := (BitVec 32)

abbrev GICH_VMCR_Type := (BitVec 32)

abbrev GICM_CLRSPI_NSR_Type := (BitVec 32)

abbrev GICM_IIDR_Type := (BitVec 32)

abbrev GICM_SETSPI_SR_Type := (BitVec 32)

abbrev GICR_CLRLPIR_Type := (BitVec 64)

abbrev GICR_IIDR_Type := (BitVec 32)

abbrev GICR_INVALLR_Type := (BitVec 64)

abbrev GICR_ISENABLER0_Type := (BitVec 32)

abbrev GICR_PARTIDR_Type := (BitVec 32)

abbrev GICR_PROPBASER_Type := (BitVec 64)

abbrev GICR_STATUSR_Type := (BitVec 32)

abbrev GICR_VPENDBASER_Type := (BitVec 64)

abbrev GICR_VSGIPENDR_Type := (BitVec 32)

abbrev GICR_WAKER_Type := (BitVec 32)

abbrev GICV_AEOIR_Type := (BitVec 32)

abbrev GICV_AIAR_Type := (BitVec 32)

abbrev GICV_CTLR_Type := (BitVec 32)

abbrev GICV_EOIR_Type := (BitVec 32)

abbrev GICV_IAR_Type := (BitVec 32)

abbrev GICV_RPR_Type := (BitVec 32)

abbrev GITS_CBASER_Type := (BitVec 64)

abbrev GITS_CTLR_Type := (BitVec 32)

abbrev GITS_IIDR_Type := (BitVec 32)

abbrev GITS_MPIDR_Type := (BitVec 32)

abbrev GITS_SGIR_Type := (BitVec 64)

abbrev GITS_TYPER_Type := (BitVec 64)

abbrev GPCCR_EL3_Type := (BitVec 64)

abbrev HAFGRTR_EL2_Type := (BitVec 64)

abbrev HCR2_Type := (BitVec 32)

abbrev HCR_EL2_Type := (BitVec 64)

abbrev HDCR_Type := (BitVec 32)

abbrev HDFGRTR_EL2_Type := (BitVec 64)

abbrev HDFGWTR_EL2_Type := (BitVec 64)

abbrev HFGRTR2_EL2_Type := (BitVec 64)

abbrev HFGWTR2_EL2_Type := (BitVec 64)

abbrev HMAIR0_Type := (BitVec 32)

abbrev HPFAR_EL2_Type := (BitVec 64)

abbrev HRMR_Type := (BitVec 32)

abbrev HSR_Type := (BitVec 32)

abbrev HSTR_Type := (BitVec 32)

abbrev HTRFCR_Type := (BitVec 32)

abbrev ICC_AP1R_EL1_Type := (BitVec 64)

abbrev ICC_ASGI1R_Type := (BitVec 64)

abbrev ICC_BPR0_Type := (BitVec 32)

abbrev ICC_BPR1_Type := (BitVec 32)

abbrev ICC_CTLR_EL3_Type := (BitVec 64)

abbrev ICC_DIR_EL1_Type := (BitVec 64)

abbrev ICC_EOIR0_EL1_Type := (BitVec 64)

abbrev ICC_EOIR1_EL1_Type := (BitVec 64)

abbrev ICC_HPPIR0_EL1_Type := (BitVec 64)

abbrev ICC_HPPIR1_EL1_Type := (BitVec 64)

abbrev ICC_HSRE_Type := (BitVec 32)

abbrev ICC_IAR0_Type := (BitVec 32)

abbrev ICC_IAR1_Type := (BitVec 32)

abbrev ICC_IGRPEN0_Type := (BitVec 32)

abbrev ICC_IGRPEN1_EL3_Type := (BitVec 64)

abbrev ICC_MCTLR_Type := (BitVec 32)

abbrev ICC_MSRE_Type := (BitVec 32)

abbrev ICC_PMR_EL1_Type := (BitVec 64)

abbrev ICC_RPR_EL1_Type := (BitVec 64)

abbrev ICC_SGI0R_EL1_Type := (BitVec 64)

abbrev ICC_SGI1R_EL1_Type := (BitVec 64)

abbrev ICC_SRE_EL1_Type := (BitVec 64)

abbrev ICC_SRE_EL3_Type := (BitVec 64)

abbrev ICH_AP0R_EL2_Type := (BitVec 64)

abbrev ICH_AP1R_EL2_Type := (BitVec 64)

abbrev ICH_EISR_EL2_Type := (BitVec 64)

abbrev ICH_ELRSR_EL2_Type := (BitVec 64)

abbrev ICH_HCR_EL2_Type := (BitVec 64)

abbrev ICH_LRC_Type := (BitVec 32)

abbrev ICH_LR_Type := (BitVec 32)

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

inductive Feature where | FEAT_AA32EL0 | FEAT_AA32EL1 | FEAT_AA32EL2 | FEAT_AA32EL3 | FEAT_AA64EL0 | FEAT_AA64EL1 | FEAT_AA64EL2 | FEAT_AA64EL3 | FEAT_EL0 | FEAT_EL1 | FEAT_EL2 | FEAT_EL3 | FEAT_AES | FEAT_AdvSIMD | FEAT_CSV2_1p1 | FEAT_CSV2_1p2 | FEAT_CSV2_2 | FEAT_CSV2_3 | FEAT_DoubleLock | FEAT_ETMv4 | FEAT_ETMv4p1 | FEAT_ETMv4p2 | FEAT_ETMv4p3 | FEAT_ETMv4p4 | FEAT_ETMv4p5 | FEAT_ETMv4p6 | FEAT_ETS2 | FEAT_FP | FEAT_GICv3 | FEAT_GICv3_LEGACY | FEAT_GICv3_TDIR | FEAT_GICv3p1 | FEAT_GICv4 | FEAT_GICv4p1 | FEAT_IVIPT | FEAT_PCSRv8 | FEAT_PMULL | FEAT_PMUv3 | FEAT_PMUv3_EXT | FEAT_PMUv3_EXT32 | FEAT_SHA1 | FEAT_SHA256 | FEAT_TRC_EXT | FEAT_TRC_SR | FEAT_nTLBPA | FEAT_CRC32 | FEAT_Debugv8p1 | FEAT_HAFDBS | FEAT_HPDS | FEAT_LOR | FEAT_LSE | FEAT_PAN | FEAT_PMUv3p1 | FEAT_RDM | FEAT_VHE | FEAT_VMID16 | FEAT_AA32BF16 | FEAT_AA32HPD | FEAT_AA32I8MM | FEAT_ASMv8p2 | FEAT_DPB | FEAT_Debugv8p2 | FEAT_EDHSR | FEAT_F32MM | FEAT_F64MM | FEAT_FP16 | FEAT_HPDS2 | FEAT_I8MM | FEAT_IESB | FEAT_LPA | FEAT_LSMAOC | FEAT_LVA | FEAT_MPAM | FEAT_PAN2 | FEAT_PCSRv8p2 | FEAT_RAS | FEAT_SHA3 | FEAT_SHA512 | FEAT_SM3 | FEAT_SM4 | FEAT_SPE | FEAT_SVE | FEAT_TTCNP | FEAT_UAO | FEAT_VPIPT | FEAT_XNX | FEAT_CCIDX | FEAT_CONSTPACFIELD | FEAT_EPAC | FEAT_FCMA | FEAT_FPAC | FEAT_FPACCOMBINE | FEAT_JSCVT | FEAT_LRCPC | FEAT_NV | FEAT_PACIMP | FEAT_PACQARMA3 | FEAT_PACQARMA5 | FEAT_PAuth | FEAT_SPEv1p1 | FEAT_AMUv1 | FEAT_BBM | FEAT_CNTSC | FEAT_DIT | FEAT_Debugv8p4 | FEAT_DotProd | FEAT_DoubleFault | FEAT_FHM | FEAT_FlagM | FEAT_IDST | FEAT_LRCPC2 | FEAT_LSE2 | FEAT_NV2 | FEAT_PMUv3p4 | FEAT_RASSAv1p1 | FEAT_RASv1p1 | FEAT_S2FWB | FEAT_SEL2 | FEAT_TLBIOS | FEAT_TLBIRANGE | FEAT_TRF | FEAT_TTL | FEAT_TTST | FEAT_BTI | FEAT_CSV2 | FEAT_CSV3 | FEAT_DPB2 | FEAT_E0PD | FEAT_EVT | FEAT_ExS | FEAT_FRINTTS | FEAT_FlagM2 | FEAT_GTG | FEAT_MTE | FEAT_MTE2 | FEAT_PMUv3p5 | FEAT_RNG | FEAT_RNG_TRAP | FEAT_SB | FEAT_SPECRES | FEAT_SSBS | FEAT_SSBS2 | FEAT_AMUv1p1 | FEAT_BF16 | FEAT_DGH | FEAT_ECV | FEAT_FGT | FEAT_HPMN0 | FEAT_MPAMv0p1 | FEAT_MPAMv1p1 | FEAT_MTPMU | FEAT_PAuth2 | FEAT_TWED | FEAT_AFP | FEAT_EBF16 | FEAT_HCX | FEAT_LPA2 | FEAT_LS64 | FEAT_LS64_ACCDATA | FEAT_LS64_V | FEAT_MTE3 | FEAT_PAN3 | FEAT_PMUv3p7 | FEAT_RPRES | FEAT_SPEv1p2 | FEAT_WFxT | FEAT_XS | FEAT_CMOW | FEAT_Debugv8p8 | FEAT_GICv3_NMI | FEAT_HBC | FEAT_MOPS | FEAT_NMI | FEAT_PMUv3_EXT64 | FEAT_PMUv3_TH | FEAT_PMUv3p8 | FEAT_SCTLR2 | FEAT_SPEv1p3 | FEAT_TCR2 | FEAT_TIDCP1 | FEAT_ADERR | FEAT_AIE | FEAT_ANERR | FEAT_CLRBHB | FEAT_CSSC | FEAT_Debugv8p9 | FEAT_DoubleFault2 | FEAT_ECBHB | FEAT_FGT2 | FEAT_HAFT | FEAT_LRCPC3 | FEAT_MTE4 | FEAT_MTE_ASYM_FAULT | FEAT_MTE_ASYNC | FEAT_MTE_CANONICAL_TAGS | FEAT_MTE_NO_ADDRESS_TAGS | FEAT_MTE_PERM | FEAT_MTE_STORE_ONLY | FEAT_MTE_TAGGED_FAR | FEAT_PCSRv8p9 | FEAT_PFAR | FEAT_PMUv3_EDGE | FEAT_PMUv3_ICNTR | FEAT_PMUv3_SS | FEAT_PMUv3p9 | FEAT_PRFMSLC | FEAT_RASSAv2 | FEAT_RASv2 | FEAT_RPRFM | FEAT_S1PIE | FEAT_S1POE | FEAT_S2PIE | FEAT_S2POE | FEAT_SPECRES2 | FEAT_SPE_CRR | FEAT_SPE_FDS | FEAT_SPEv1p4 | FEAT_SPMU | FEAT_THE | FEAT_DoPD | FEAT_ETE | FEAT_SVE2 | FEAT_SVE_AES | FEAT_SVE_BitPerm | FEAT_SVE_PMULL128 | FEAT_SVE_SHA3 | FEAT_SVE_SM4 | FEAT_TME | FEAT_TRBE | FEAT_ETEv1p1 | FEAT_BRBE | FEAT_ETEv1p2 | FEAT_RME | FEAT_SME | FEAT_SME_F64F64 | FEAT_SME_FA64 | FEAT_SME_I16I64 | FEAT_BRBEv1p1 | FEAT_MEC | FEAT_SME2 | FEAT_ABLE | FEAT_CHK | FEAT_D128 | FEAT_EBEP | FEAT_ETEv1p3 | FEAT_GCS | FEAT_ITE | FEAT_LSE128 | FEAT_LVA3 | FEAT_SEBEP | FEAT_SME2p1 | FEAT_SME_F16F16 | FEAT_SVE2p1 | FEAT_SVE_B16B16 | FEAT_SYSINSTR128 | FEAT_SYSREG128 | FEAT_TRBE_EXT | FEAT_TRBE_MPAM
  deriving BEq, Inhabited
  open Feature

inductive ArchVersion where | v8Ap0 | v8Ap1 | v8Ap2 | v8Ap3 | v8Ap4 | v8Ap5 | v8Ap6 | v8Ap7 | v8Ap8 | v8Ap9 | v9Ap0 | v9Ap1 | v9Ap2 | v9Ap3 | v9Ap4
  deriving BEq, Inhabited
  open ArchVersion

inductive Signal where | Signal_Low | Signal_High
  deriving BEq, Inhabited
  open Signal

inductive SecurityState where | SS_NonSecure | SS_Root | SS_Realm | SS_Secure
  deriving BEq, Inhabited
  open SecurityState

structure ProcState where
  N : (BitVec 1)
  Z : (BitVec 1)
  C : (BitVec 1)
  V : (BitVec 1)
  D : (BitVec 1)
  A : (BitVec 1)
  I : (BitVec 1)
  F : (BitVec 1)
  EXLOCK : (BitVec 1)
  PAN : (BitVec 1)
  UAO : (BitVec 1)
  DIT : (BitVec 1)
  TCO : (BitVec 1)
  PM : (BitVec 1)
  PPEND : (BitVec 1)
  BTYPE : (BitVec 2)
  ZA : (BitVec 1)
  SM : (BitVec 1)
  ALLINT : (BitVec 1)
  SS : (BitVec 1)
  IL : (BitVec 1)
  EL : (BitVec 2)
  nRW : (BitVec 1)
  SP : (BitVec 1)
  Q : (BitVec 1)
  GE : (BitVec 4)
  SSBS : (BitVec 1)
  IT : (BitVec 8)
  J : (BitVec 1)
  T : (BitVec 1)
  E : (BitVec 1)
  M : (BitVec 5)
  deriving BEq, Inhabited

inductive PrivilegeLevel where | PL3 | PL2 | PL1 | PL0
  deriving BEq, Inhabited
  open PrivilegeLevel

inductive InstrSet where | InstrSet_A64 | InstrSet_A32 | InstrSet_T32
  deriving BEq, Inhabited
  open InstrSet

inductive DSBAlias where | DSBAlias_SSBB | DSBAlias_PSSBB | DSBAlias_DSB
  deriving BEq, Inhabited
  open DSBAlias

inductive WFxType where | WFxType_WFE | WFxType_WFI | WFxType_WFET | WFxType_WFIT
  deriving BEq, Inhabited
  open WFxType

inductive ExceptionalOccurrenceTargetState where | AArch32_NonDebugState | AArch64_NonDebugState | DebugState
  deriving BEq, Inhabited
  open ExceptionalOccurrenceTargetState

inductive PARTIDspaceType where | PIdSpace_Secure | PIdSpace_Root | PIdSpace_Realm | PIdSpace_NonSecure
  deriving BEq, Inhabited
  open PARTIDspaceType

inductive AccessType where | AccessType_IFETCH | AccessType_GPR | AccessType_ASIMD | AccessType_SVE | AccessType_SME | AccessType_IC | AccessType_DC | AccessType_DCZero | AccessType_AT | AccessType_NV2 | AccessType_SPE | AccessType_GCS | AccessType_GPTW | AccessType_TTW
  deriving BEq, Inhabited
  open AccessType

inductive MemOp where | MemOp_LOAD | MemOp_STORE | MemOp_PREFETCH
  deriving BEq, Inhabited
  open MemOp

inductive VARange where | VARange_LOWER | VARange_UPPER
  deriving BEq, Inhabited
  open VARange

inductive MemAtomicOp where | MemAtomicOp_GCSSS1 | MemAtomicOp_ADD | MemAtomicOp_BIC | MemAtomicOp_EOR | MemAtomicOp_ORR | MemAtomicOp_SMAX | MemAtomicOp_SMIN | MemAtomicOp_UMAX | MemAtomicOp_UMIN | MemAtomicOp_SWP | MemAtomicOp_CAS
  deriving BEq, Inhabited
  open MemAtomicOp

inductive CacheOp where | CacheOp_Clean | CacheOp_Invalidate | CacheOp_CleanInvalidate
  deriving BEq, Inhabited
  open CacheOp

inductive CacheOpScope where | CacheOpScope_SetWay | CacheOpScope_PoU | CacheOpScope_PoC | CacheOpScope_PoE | CacheOpScope_PoP | CacheOpScope_PoDP | CacheOpScope_PoPA | CacheOpScope_ALLU | CacheOpScope_ALLUIS
  deriving BEq, Inhabited
  open CacheOpScope

inductive CacheType where | CacheType_Data | CacheType_Tag | CacheType_Data_Tag | CacheType_Instruction
  deriving BEq, Inhabited
  open CacheType

inductive CachePASpace where | CPAS_NonSecure | CPAS_Any | CPAS_RealmNonSecure | CPAS_Realm | CPAS_Root | CPAS_SecureNonSecure | CPAS_Secure
  deriving BEq, Inhabited
  open CachePASpace

inductive MemType where | MemType_Normal | MemType_Device
  deriving BEq, Inhabited
  open MemType

inductive DeviceType where | DeviceType_GRE | DeviceType_nGRE | DeviceType_nGnRE | DeviceType_nGnRnE
  deriving BEq, Inhabited
  open DeviceType

structure MemAttrHints where
  attrs : (BitVec 2)
  hints : (BitVec 2)
  transient : Bool
  deriving BEq, Inhabited

inductive Shareability where | Shareability_NSH | Shareability_ISH | Shareability_OSH
  deriving BEq, Inhabited
  open Shareability

inductive MemTagType where | MemTag_Untagged | MemTag_AllocationTagged | MemTag_CanonicallyTagged
  deriving BEq, Inhabited
  open MemTagType

inductive PASpace where | PAS_NonSecure | PAS_Secure | PAS_Root | PAS_Realm
  deriving BEq, Inhabited
  open PASpace

inductive GPCF where | GPCF_None | GPCF_AddressSize | GPCF_Walk | GPCF_EABT | GPCF_Fail
  deriving BEq, Inhabited
  open GPCF

inductive Fault where | Fault_None | Fault_AccessFlag | Fault_Alignment | Fault_Background | Fault_Domain | Fault_Permission | Fault_Translation | Fault_AddressSize | Fault_SyncExternal | Fault_SyncExternalOnWalk | Fault_SyncParity | Fault_SyncParityOnWalk | Fault_GPCFOnWalk | Fault_GPCFOnOutput | Fault_AsyncParity | Fault_AsyncExternal | Fault_TagCheck | Fault_Debug | Fault_TLBConflict | Fault_BranchTarget | Fault_HWUpdateAccessFlag | Fault_Lockdown | Fault_Exclusive | Fault_ICacheMaint
  deriving BEq, Inhabited
  open Fault

inductive ErrorState where | ErrorState_UC | ErrorState_UEU | ErrorState_UEO | ErrorState_UER | ErrorState_CE | ErrorState_Uncategorized | ErrorState_IMPDEF
  deriving BEq, Inhabited
  open ErrorState

structure Permissions where
  ap_table : (BitVec 2)
  xn_table : (BitVec 1)
  pxn_table : (BitVec 1)
  uxn_table : (BitVec 1)
  ap : (BitVec 3)
  xn : (BitVec 1)
  uxn : (BitVec 1)
  pxn : (BitVec 1)
  ppi : (BitVec 4)
  upi : (BitVec 4)
  ndirty : (BitVec 1)
  s2pi : (BitVec 4)
  s2dirty : (BitVec 1)
  po_index : (BitVec 4)
  s2po_index : (BitVec 4)
  s2ap : (BitVec 2)
  s2tag_na : (BitVec 1)
  s2xnx : (BitVec 1)
  s2xn : (BitVec 1)
  deriving BEq, Inhabited

structure S1AccessControls where
  r : (BitVec 1)
  w : (BitVec 1)
  x : (BitVec 1)
  gcs : (BitVec 1)
  overlay : Bool
  or : (BitVec 1)
  ow : (BitVec 1)
  ox : (BitVec 1)
  wxn : (BitVec 1)
  deriving BEq, Inhabited

structure S2AccessControls where
  r : (BitVec 1)
  w : (BitVec 1)
  x : (BitVec 1)
  r_rcw : (BitVec 1)
  w_rcw : (BitVec 1)
  r_mmu : (BitVec 1)
  w_mmu : (BitVec 1)
  toplevel0 : (BitVec 1)
  toplevel1 : (BitVec 1)
  overlay : Bool
  or : (BitVec 1)
  ow : (BitVec 1)
  ox : (BitVec 1)
  or_rcw : (BitVec 1)
  ow_rcw : (BitVec 1)
  or_mmu : (BitVec 1)
  ow_mmu : (BitVec 1)
  deriving BEq, Inhabited

inductive MBReqDomain where | MBReqDomain_Nonshareable | MBReqDomain_InnerShareable | MBReqDomain_OuterShareable | MBReqDomain_FullSystem
  deriving BEq, Inhabited
  open MBReqDomain

inductive MBReqTypes where | MBReqTypes_Reads | MBReqTypes_Writes | MBReqTypes_All
  deriving BEq, Inhabited
  open MBReqTypes

inductive PrefetchHint where | Prefetch_READ | Prefetch_WRITE | Prefetch_EXEC
  deriving BEq, Inhabited
  open PrefetchHint

inductive Unpredictable where | Unpredictable_VMSR | Unpredictable_WBOVERLAPLD | Unpredictable_WBOVERLAPST | Unpredictable_LDPOVERLAP | Unpredictable_BASEOVERLAP | Unpredictable_DATAOVERLAP | Unpredictable_DEVPAGE2 | Unpredictable_INSTRDEVICE | Unpredictable_RESCPACR | Unpredictable_RESMAIR | Unpredictable_S1CTAGGED | Unpredictable_S2RESMEMATTR | Unpredictable_RESTEXCB | Unpredictable_RESPRRR | Unpredictable_RESDACR | Unpredictable_RESVTCRS | Unpredictable_RESTnSZ | Unpredictable_RESTCF | Unpredictable_DEVICETAGSTORE | Unpredictable_OORTnSZ | Unpredictable_LARGEIPA | Unpredictable_ESRCONDPASS | Unpredictable_ILZEROIT | Unpredictable_ILZEROT | Unpredictable_BPVECTORCATCHPRI | Unpredictable_VCMATCHHALF | Unpredictable_VCMATCHDAPA | Unpredictable_WPMASKANDBAS | Unpredictable_WPBASCONTIGUOUS | Unpredictable_RESWPMASK | Unpredictable_WPMASKEDBITS | Unpredictable_RESBPWPCTRL | Unpredictable_BPNOTIMPL | Unpredictable_RESBPTYPE | Unpredictable_RESMDSELR | Unpredictable_BPNOTCTXCMP | Unpredictable_BPMATCHHALF | Unpredictable_BPMISMATCHHALF | Unpredictable_BPLINKINGDISABLED | Unpredictable_RESBPMASK | Unpredictable_BPMASK | Unpredictable_BPMASKEDBITS | Unpredictable_BPLINKEDADDRMATCH | Unpredictable_RESTARTALIGNPC | Unpredictable_RESTARTZEROUPPERPC | Unpredictable_ZEROUPPER | Unpredictable_ERETZEROUPPERPC | Unpredictable_A32FORCEALIGNPC | Unpredictable_SMD | Unpredictable_NONFAULT | Unpredictable_SVEZEROUPPER | Unpredictable_SVELDNFDATA | Unpredictable_SVELDNFZERO | Unpredictable_CHECKSPNONEACTIVE | Unpredictable_SMEZEROUPPER | Unpredictable_NVNV1 | Unpredictable_Shareability | Unpredictable_AFUPDATE | Unpredictable_DBUPDATE | Unpredictable_IESBinDebug | Unpredictable_BADPMSFCR | Unpredictable_ZEROBTYPE | Unpredictable_EL2TIMESTAMP | Unpredictable_EL1TIMESTAMP | Unpredictable_RESERVEDNSxB | Unpredictable_WFxTDEBUG | Unpredictable_LS64UNSUPPORTED | Unpredictable_MISALIGNEDATOMIC | Unpredictable_CLEARERRITEZERO | Unpredictable_ALUEXCEPTIONRETURN | Unpredictable_IGNORETRAPINDEBUG | Unpredictable_DBGxVR_RESS | Unpredictable_PMUEVENTCOUNTER | Unpredictable_PMSCR_PCT | Unpredictable_CounterReservedForEL2 | Unpredictable_BRBFILTRATE | Unpredictable_MOPSOVERLAP31 | Unpredictable_STOREONLYTAGCHECKEDCAS | Unpredictable_RESTC
  deriving BEq, Inhabited
  open Unpredictable

inductive Constraint where | Constraint_NONE | Constraint_UNKNOWN | Constraint_UNDEF | Constraint_UNDEFEL0 | Constraint_NOP | Constraint_TRUE | Constraint_FALSE | Constraint_DISABLED | Constraint_UNCOND | Constraint_COND | Constraint_ADDITIONAL_DECODE | Constraint_WBSUPPRESS | Constraint_FAULT | Constraint_LIMITED_ATOMICITY | Constraint_NVNV1_00 | Constraint_NVNV1_01 | Constraint_NVNV1_11 | Constraint_EL1TIMESTAMP | Constraint_EL2TIMESTAMP | Constraint_OSH | Constraint_ISH | Constraint_NSH | Constraint_NC | Constraint_WT | Constraint_WB | Constraint_FORCE | Constraint_FORCENOSLCHECK | Constraint_MAPTOALLOCATED | Constraint_PMSCR_PCT_VIRT
  deriving BEq, Inhabited
  open Constraint

inductive RestrictType where | RestrictType_DataValue | RestrictType_ControlFlow | RestrictType_CachePrefetch | RestrictType_Other
  deriving BEq, Inhabited
  open RestrictType

inductive FPExc where | FPExc_InvalidOp | FPExc_DivideByZero | FPExc_Overflow | FPExc_Underflow | FPExc_Inexact | FPExc_InputDenorm
  deriving BEq, Inhabited
  open FPExc

inductive FPRounding where | FPRounding_TIEEVEN | FPRounding_POSINF | FPRounding_NEGINF | FPRounding_ZERO | FPRounding_TIEAWAY | FPRounding_ODD
  deriving BEq, Inhabited
  open FPRounding

inductive FPType where | FPType_Zero | FPType_Denormal | FPType_Nonzero | FPType_Infinity | FPType_QNaN | FPType_SNaN
  deriving BEq, Inhabited
  open FPType

inductive BranchType where | BranchType_DIRCALL | BranchType_INDCALL | BranchType_ERET | BranchType_DBGEXIT | BranchType_RET | BranchType_DIR | BranchType_INDIR | BranchType_EXCEPTION | BranchType_TMFAIL | BranchType_RESET | BranchType_UNKNOWN
  deriving BEq, Inhabited
  open BranchType

inductive InterruptID where | InterruptID_PMUIRQ | InterruptID_COMMIRQ | InterruptID_CTIIRQ | InterruptID_COMMRX | InterruptID_COMMTX | InterruptID_CNTP | InterruptID_CNTHP | InterruptID_CNTHPS | InterruptID_CNTPS | InterruptID_CNTV | InterruptID_CNTHV | InterruptID_CNTHVS | InterruptID_PMBIRQ
  deriving BEq, Inhabited
  open InterruptID

inductive Exception where | Exception_Uncategorized | Exception_WFxTrap | Exception_CP15RTTrap | Exception_CP15RRTTrap | Exception_CP14RTTrap | Exception_CP14DTTrap | Exception_CP14RRTTrap | Exception_AdvSIMDFPAccessTrap | Exception_FPIDTrap | Exception_LDST64BTrap | Exception_PACTrap | Exception_IllegalState | Exception_SupervisorCall | Exception_HypervisorCall | Exception_MonitorCall | Exception_SystemRegisterTrap | Exception_ERetTrap | Exception_InstructionAbort | Exception_PCAlignment | Exception_DataAbort | Exception_NV2DataAbort | Exception_PACFail | Exception_SPAlignment | Exception_FPTrappedException | Exception_SError | Exception_Breakpoint | Exception_SoftwareStep | Exception_Watchpoint | Exception_NV2Watchpoint | Exception_SoftwareBreakpoint | Exception_VectorCatch | Exception_IRQ | Exception_SVEAccessTrap | Exception_SMEAccessTrap | Exception_TSTARTAccessTrap | Exception_GPC | Exception_BranchTarget | Exception_MemCpyMemSet | Exception_GCSFail | Exception_SystemRegister128Trap | Exception_FIQ
  deriving BEq, Inhabited
  open Exception

inductive TranslationStage where | TranslationStage_1 | TranslationStage_12
  deriving BEq, Inhabited
  open TranslationStage

inductive ATAccess where | ATAccess_Read | ATAccess_Write | ATAccess_ReadPAN | ATAccess_WritePAN
  deriving BEq, Inhabited
  open ATAccess

inductive Regime where | Regime_EL3 | Regime_EL30 | Regime_EL2 | Regime_EL20 | Regime_EL10
  deriving BEq, Inhabited
  open Regime

inductive TGx where | TGx_4KB | TGx_16KB | TGx_64KB
  deriving BEq, Inhabited
  open TGx

inductive DescriptorType where | DescriptorType_Table | DescriptorType_Leaf | DescriptorType_Invalid
  deriving BEq, Inhabited
  open DescriptorType

inductive SDFType where | SDFType_Table | SDFType_Invalid | SDFType_Supersection | SDFType_Section | SDFType_LargePage | SDFType_SmallPage
  deriving BEq, Inhabited
  open SDFType

inductive SVECmp where | Cmp_EQ | Cmp_NE | Cmp_GE | Cmp_GT | Cmp_LT | Cmp_LE | Cmp_UN
  deriving BEq, Inhabited
  open SVECmp

abbrev MAX_VL  : Int := 2048

inductive SMEExceptionType where | SMEExceptionType_AccessTrap | SMEExceptionType_Streaming | SMEExceptionType_NotStreaming | SMEExceptionType_InactiveZA | SMEExceptionType_InaccessibleZT0
  deriving BEq, Inhabited
  open SMEExceptionType

inductive GCSInstruction where | GCSInstType_PRET | GCSInstType_POPM | GCSInstType_PRETAA | GCSInstType_PRETAB | GCSInstType_SS1 | GCSInstType_SS2 | GCSInstType_POPCX | GCSInstType_POPX
  deriving BEq, Inhabited
  open GCSInstruction

inductive MOPSStage where | MOPSStage_Prologue | MOPSStage_Main | MOPSStage_Epilogue
  deriving BEq, Inhabited
  open MOPSStage

structure TMState where
  depth : Int
  Rt : Int
  nPC : (BitVec 64)
  X : (Vector (BitVec 64) 31)
  Z : (Vector (BitVec 2048) 32)
  P : (Vector (BitVec 256) 16)
  FFR : (BitVec 256)
  SP : (BitVec 64)
  FPCR : (BitVec 64)
  FPSR : (BitVec 64)
  ICC_PMR_EL1 : (BitVec 64)
  GCSPR_ELx : (BitVec 64)
  nzcv : (BitVec 4)
  D : (BitVec 1)
  A : (BitVec 1)
  I : (BitVec 1)
  F : (BitVec 1)
  deriving BEq, Inhabited

inductive TMFailure where | TMFailure_CNCL | TMFailure_DBG | TMFailure_ERR | TMFailure_NEST | TMFailure_SIZE | TMFailure_MEM | TMFailure_TRIVIAL | TMFailure_IMP
  deriving BEq, Inhabited
  open TMFailure

inductive PGSe where | PGS_4KB | PGS_16KB | PGS_64KB
  deriving BEq, Inhabited
  open PGSe

structure GPTTable where
  address : (BitVec 56)
  deriving BEq, Inhabited

structure GPTEntry where
  gpi : (BitVec 4)
  size : Int
  contig_size : Int
  level : Int
  pa : (BitVec 56)
  deriving BEq, Inhabited

inductive TimeStamp where | TimeStamp_None | TimeStamp_CoreSight | TimeStamp_Physical | TimeStamp_OffsetPhysical | TimeStamp_Virtual
  deriving BEq, Inhabited
  open TimeStamp

inductive OpType where | OpType_Load | OpType_Store | OpType_LoadAtomic | OpType_Branch | OpType_Other
  deriving BEq, Inhabited
  open OpType

inductive CountOp where | CountOp_CLZ | CountOp_CLS | CountOp_CNT
  deriving BEq, Inhabited
  open CountOp

inductive ExtendType where | ExtendType_SXTB | ExtendType_SXTH | ExtendType_SXTW | ExtendType_SXTX | ExtendType_UXTB | ExtendType_UXTH | ExtendType_UXTW | ExtendType_UXTX
  deriving BEq, Inhabited
  open ExtendType

inductive FPMaxMinOp where | FPMaxMinOp_MAX | FPMaxMinOp_MIN | FPMaxMinOp_MAXNUM | FPMaxMinOp_MINNUM
  deriving BEq, Inhabited
  open FPMaxMinOp

inductive FPUnaryOp where | FPUnaryOp_ABS | FPUnaryOp_MOV | FPUnaryOp_NEG | FPUnaryOp_SQRT
  deriving BEq, Inhabited
  open FPUnaryOp

inductive FPConvOp where | FPConvOp_CVT_FtoI | FPConvOp_CVT_ItoF | FPConvOp_MOV_FtoI | FPConvOp_MOV_ItoF | FPConvOp_CVT_FtoI_JS
  deriving BEq, Inhabited
  open FPConvOp

inductive MoveWideOp where | MoveWideOp_N | MoveWideOp_Z | MoveWideOp_K
  deriving BEq, Inhabited
  open MoveWideOp

inductive ShiftType where | ShiftType_LSL | ShiftType_LSR | ShiftType_ASR | ShiftType_ROR
  deriving BEq, Inhabited
  open ShiftType

inductive LogicalOp where | LogicalOp_AND | LogicalOp_EOR | LogicalOp_ORR
  deriving BEq, Inhabited
  open LogicalOp

inductive SystemHintOp where | SystemHintOp_NOP | SystemHintOp_YIELD | SystemHintOp_WFE | SystemHintOp_WFI | SystemHintOp_SEV | SystemHintOp_SEVL | SystemHintOp_DGH | SystemHintOp_ESB | SystemHintOp_PSB | SystemHintOp_TSB | SystemHintOp_BTI | SystemHintOp_WFET | SystemHintOp_WFIT | SystemHintOp_CLRBHB | SystemHintOp_GCSB | SystemHintOp_CHKFEAT | SystemHintOp_CSDB
  deriving BEq, Inhabited
  open SystemHintOp

inductive PSTATEField where | PSTATEField_DAIFSet | PSTATEField_DAIFClr | PSTATEField_PAN | PSTATEField_UAO | PSTATEField_DIT | PSTATEField_SSBS | PSTATEField_TCO | PSTATEField_SVCRSM | PSTATEField_SVCRZA | PSTATEField_SVCRSMZA | PSTATEField_ALLINT | PSTATEField_PM | PSTATEField_SP
  deriving BEq, Inhabited
  open PSTATEField

inductive TLBILevel where | TLBILevel_Any | TLBILevel_Last
  deriving BEq, Inhabited
  open TLBILevel

inductive TLBIOp where | TLBIOp_DALL | TLBIOp_DASID | TLBIOp_DVA | TLBIOp_IALL | TLBIOp_IASID | TLBIOp_IVA | TLBIOp_ALL | TLBIOp_ASID | TLBIOp_IPAS2 | TLBIPOp_IPAS2 | TLBIOp_VAA | TLBIOp_VA | TLBIPOp_VAA | TLBIPOp_VA | TLBIOp_VMALL | TLBIOp_VMALLS12 | TLBIOp_RIPAS2 | TLBIPOp_RIPAS2 | TLBIOp_RVAA | TLBIOp_RVA | TLBIPOp_RVAA | TLBIPOp_RVA | TLBIOp_RPA | TLBIOp_PAALL
  deriving BEq, Inhabited
  open TLBIOp

inductive TLBIMemAttr where | TLBI_AllAttr | TLBI_ExcludeXS
  deriving BEq, Inhabited
  open TLBIMemAttr

inductive VBitOp where | VBitOp_VBIF | VBitOp_VBIT | VBitOp_VBSL | VBitOp_VEOR
  deriving BEq, Inhabited
  open VBitOp

inductive CompareOp where | CompareOp_GT | CompareOp_GE | CompareOp_EQ | CompareOp_LE | CompareOp_LT
  deriving BEq, Inhabited
  open CompareOp

inductive ImmediateOp where | ImmediateOp_MOVI | ImmediateOp_MVNI | ImmediateOp_ORR | ImmediateOp_BIC
  deriving BEq, Inhabited
  open ImmediateOp

inductive ReduceOp where | ReduceOp_FMINNUM | ReduceOp_FMAXNUM | ReduceOp_FMIN | ReduceOp_FMAX | ReduceOp_FADD | ReduceOp_ADD
  deriving BEq, Inhabited
  open ReduceOp

inductive CrossTriggerIn where | CrossTriggerIn_CrossHalt | CrossTriggerIn_PMUOverflow | CrossTriggerIn_RSVD2 | CrossTriggerIn_RSVD3 | CrossTriggerIn_TraceExtOut0 | CrossTriggerIn_TraceExtOut1 | CrossTriggerIn_TraceExtOut2 | CrossTriggerIn_TraceExtOut3
  deriving BEq, Inhabited
  open CrossTriggerIn

structure InterruptReq where
  take_SE : Bool
  take_vSE : Bool
  take_IRQ : Bool
  take_vIRQ : Bool
  take_FIQ : Bool
  take_vFIQ : Bool
  iesb_req : Bool
  deriving BEq, Inhabited

inductive __InstrEnc where | __A64 | __A32 | __T16 | __T32
  deriving BEq, Inhabited
  open __InstrEnc

inductive SRType where | SRType_LSL | SRType_LSR | SRType_ASR | SRType_ROR | SRType_RRX
  deriving BEq, Inhabited
  open SRType

inductive VCGEType where | VCGEType_signed | VCGEType_unsigned | VCGEType_fp
  deriving BEq, Inhabited
  open VCGEType

inductive VFPNegMul where | VFPNegMul_VNMLA | VFPNegMul_VNMLS | VFPNegMul_VNMUL
  deriving BEq, Inhabited
  open VFPNegMul

inductive VCGTtype where | VCGTtype_signed | VCGTtype_unsigned | VCGTtype_fp
  deriving BEq, Inhabited
  open VCGTtype

inductive VBitOps where | VBitOps_VBIF | VBitOps_VBIT | VBitOps_VBSL
  deriving BEq, Inhabited
  open VBitOps

abbrev CNTVOFF_EL2_Type := (BitVec 64)

abbrev SP_EL0_Type := (BitVec 64)

abbrev SP_EL3_Type := (BitVec 64)

abbrev ELR_EL1_Type := (BitVec 64)

abbrev VBAR_EL2_Type := (BitVec 64)

abbrev HIFAR_Type := (BitVec 32)

abbrev IFAR_Type := (BitVec 32)

inductive arm_acc_type where
  | SAcc_ASIMD (_ : Bool)
  | SAcc_SVE (_ : Bool)
  | SAcc_SME (_ : Bool)
  | SAcc_IC (_ : Unit)
  | SAcc_DC (_ : Unit)
  | SAcc_DCZero (_ : Unit)
  | SAcc_AT (_ : Unit)
  | SAcc_NV2 (_ : Unit)
  | SAcc_SPE (_ : Unit)
  | SAcc_GCS (_ : Unit)
  | SAcc_GPTW (_ : Unit)
  deriving Inhabited, BEq
  open arm_acc_type

abbrev APIBKeyLo_EL1_Type := (BitVec 64)

abbrev APDBKeyLo_EL1_Type := (BitVec 64)

abbrev CTIDEVID1_Type := (BitVec 32)

abbrev DBGWFAR_Type := (BitVec 32)

abbrev JMCR_Type := (BitVec 32)

abbrev CNTFRQ_EL0_Type := (BitVec 64)

abbrev ID_AA64AFR0_EL1_Type := (BitVec 64)

abbrev PMEVCNTR_EL0_Type := (BitVec 64)

abbrev REVIDR_EL1_Type := (BitVec 64)

abbrev ACTLR_EL1_Type := (BitVec 64)

abbrev AFSR0_EL3_Type := (BitVec 64)

abbrev TPIDR_EL3_Type := (BitVec 64)

abbrev SCXTNUM_EL1_Type := (BitVec 64)

abbrev TPIDR2_EL0_Type := (BitVec 64)

abbrev AMAIR2_EL3_Type := (BitVec 64)

abbrev CNTVOFF_Type := (BitVec 64)

abbrev ERXMISC0_EL1_Type := (BitVec 64)

abbrev ERXCTLR_EL1_Type := (BitVec 64)

abbrev ERXMISC2_EL1_Type := (BitVec 64)

abbrev HACTLR_Type := (BitVec 32)

abbrev ICV_AP1R_Type := (BitVec 32)

abbrev ACTLR_Type := (BitVec 32)

abbrev AIDR_Type := (BitVec 32)

abbrev HAMAIR1_Type := (BitVec 32)

abbrev HTPIDR_Type := (BitVec 32)

abbrev ERXFR_Type := (BitVec 32)

abbrev ERXCTLR2_Type := (BitVec 32)

abbrev ERXMISC4_Type := (BitVec 32)

abbrev ERXSTATUS_Type := (BitVec 32)

inductive BarrierExt where
  | Barrier_CSDB (_ : Unit)
  deriving Inhabited, BEq, Repr
  open BarrierExt

/-- Register bank of type `(Vector (BitVec 32) 16)` (8 registers). -/
inductive Bank_Vector_BitVec_32_16 : Type where
  | _AMEVTYPER1
  | _ICH_LRC
  | _ICH_LR
  | _DBGWVR
  | _DBGWCR
  | _DBGBXVR
  | _DBGBVR
  | _DBGBCR
  deriving DecidableEq

/-- Register bank of type `(Vector (BitVec 32) 4)` (8 registers). -/
inductive Bank_Vector_BitVec_32_4 : Type where
  | _AMEVTYPER0
  | _ICC_AP0R
  | _ICH_AP0R
  | _ICH_AP1R
  | _ICC_AP1R_NS
  | _ICC_AP1R_S
  | _ICV_AP1R
  | _ICV_AP0R
  deriving DecidableEq

/-- Register bank of type `(Vector (BitVec 64) 32)` (7 registers). -/
inductive Bank_Vector_BitVec_64_32 : Type where
  | BRBSRC_EL1
  | BRBTGT_EL1
  | BRBINF_EL1
  | PMEVCNTR_EL0
  | SPESampleAddress
  | PMEVTYPER_EL0
  | _Dclone
  deriving DecidableEq

/-- Register bank of type `(Vector (BitVec 64) 16)` (6 registers). -/
inductive Bank_Vector_BitVec_64_16 : Type where
  | AMEVTYPER1_EL0
  | AMEVCNTVOFF1_EL2
  | _AMEVCNTR1
  | AMEVCNTVOFF0_EL2
  | AMEVCNTR1_EL0
  | ICH_LR_EL2
  deriving DecidableEq

/-- Register bank of type `(Vector (BitVec 64) 4)` (11 registers). -/
inductive Bank_Vector_BitVec_64_4 : Type where
  | _AMEVCNTR0_EL0
  | AMEVCNTR0
  | ICV_AP1R_EL1
  | ICV_AP0R_EL1
  | ICC_AP1R_EL1_NS
  | ICC_AP1R_EL1_S
  | ICH_AP0R_EL2
  | ICH_AP1R_EL2
  | ICC_AP0R_EL1
  | AMEVTYPER0_EL0
  | ERRnFR
  deriving DecidableEq

/-- Register bank of type `(Vector (BitVec 32) 31)` (2 registers). -/
inductive Bank_Vector_BitVec_32_31 : Type where
  | _PMEVCNTR
  | _PMEVTYPER
  deriving DecidableEq

/-- Register bank of type `Int` (28 registers). -/
inductive Bank_Int : Type where
  | SMCR_EL3_LEN_VALUE
  | CPTR_EL3_ESM_VALUE
  | CPTR_EL3_EZ_VALUE
  | ZCR_EL3_LEN_VALUE
  | __supported_va_size
  | __gmid_log2_block_size
  | __dczid_log2_block_size
  | __supported_pa_size
  | __max_implemented_sveveclen
  | __max_implemented_smeveclen
  | __has_sve_extended_bf16
  | __block_bbm_implemented
  | __last_cycle_count
  | SPERecordSize
  | __clock_divider
  | __cycle_count
  | NUM_GIC_LIST_REGS
  | NUM_GIC_PRIORITY_BITS
  | NUM_GIC_PREEMPTION_BITS
  | NUM_BRBE_RECORDS
  | NUM_PMU_COUNTERS
  | NUM_AMU_CG1_MONITORS
  | NUM_AMU_CG0_MONITORS
  | NUM_AMU_COUNTER_GROUPS
  | __num_ctx_breakpoints
  | NUM_WATCHPOINTS
  | NUM_BREAKPOINTS
  | SEE
  deriving DecidableEq

/-- Register bank of type `(BitVec 1)` (2 registers). -/
inductive Bank_BitVec_1 : Type where
  | CFG_RMR_AA64
  | EventRegister
  deriving DecidableEq

/-- Register bank of type `(BitVec 56)` (16 registers). -/
inductive Bank_BitVec_56 : Type where
  | __DBG_ROM_ADDR
  | __PMUBase
  | __GICITSControlBase
  | __GICDistBase
  | __GICCPUInterfaceBase
  | __ExtDebugBase
  | __CNTControlBase
  | __CTIBase
  | __ETEBase
  | __VLPI_base
  | __SGI_base
  | __RD_base
  | __CNTCTLBase
  | __CNTEL0BaseN
  | __CNTBaseN
  | __CNTReadBase
  deriving DecidableEq

/-- Register bank of type `(BitVec 16)` (4 registers). -/
inductive Bank_BitVec_16 : Type where
  | __g1_activity_monitor_offset_implemented
  | __g1_activity_monitor_implemented
  | __mpam_partid_max
  | SPESampleDataSource
  deriving DecidableEq

/-- Register bank of type `(BitVec 4)` (7 registers). -/
inductive Bank_BitVec_4 : Type where
  | __rme_l0gptsz
  | __mecid_width
  | __exclusive_granule_size
  | __mte_implemented
  | __mpam_major
  | __mpam_frac
  | __currentCond
  deriving DecidableEq

/-- Register bank of type `(BitVec 128)` (8 registers). -/
inductive Bank_BitVec_128 : Type where
  | _PAR_EL1
  | RCWSMASK_EL1
  | RCWMASK_EL1
  | _VTTBR_EL2
  | TTBR1_EL2
  | _TTBR1_EL1
  | _TTBR0_EL2
  | _TTBR0_EL1
  deriving DecidableEq

/-- Register bank of type `(Vector Bool 32)` (3 registers). -/
inductive Bank_Vector_Bool_32 : Type where
  | SPESampleCounterValid
  | SPESampleCounterPending
  | SPESampleAddressValid
  deriving DecidableEq

/-- Register bank of type `(Vector (BitVec 64) 64)` (7 registers). -/
inductive Bank_Vector_BitVec_64_64 : Type where
  | DBGWVR_EL1
  | DBGWCR_EL1
  | DBGBVR_EL1
  | DBGBCR_EL1
  | Records_TGT
  | Records_SRC
  | Records_INF
  deriving DecidableEq

/-- Register bank of type `(BitVec 8)` (2 registers). -/
inductive Bank_BitVec_8 : Type where
  | __mpam_pmg_max
  | SPESampleSubclass
  deriving DecidableEq

/-- Register bank of type `(BitVec 2)` (3 registers). -/
inductive Bank_BitVec_2 : Type where
  | __impdef_TG1
  | __impdef_TG0
  | SPESampleClass
  deriving DecidableEq

/-- Register bank of type `(Vector (BitVec 64) 7)` (2 registers). -/
inductive Bank_Vector_BitVec_64_7 : Type where
  | __DCACHE_CCSIDR_RESET
  | __ICACHE_CCSIDR_RESET
  deriving DecidableEq

