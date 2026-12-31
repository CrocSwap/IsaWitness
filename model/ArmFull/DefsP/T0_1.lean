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
abbrev ICH_ELRSR_Type := (BitVec 32)

abbrev ICH_LRC_Type := (BitVec 32)

abbrev ICH_MISR_EL2_Type := (BitVec 64)

abbrev ICH_VMCR_Type := (BitVec 32)

abbrev ICV_AP1R_EL1_Type := (BitVec 64)

abbrev ICV_BPR1_EL1_Type := (BitVec 64)

abbrev ICV_CTLR_Type := (BitVec 32)

abbrev ICV_EOIR0_EL1_Type := (BitVec 64)

abbrev ICV_EOIR1_Type := (BitVec 32)

abbrev ICV_HPPIR1_EL1_Type := (BitVec 64)

abbrev ICV_IAR0_Type := (BitVec 32)

abbrev ICV_IGRPEN0_EL1_Type := (BitVec 64)

abbrev ICV_IGRPEN1_Type := (BitVec 32)

abbrev ICV_PMR_Type := (BitVec 32)

abbrev ID_AA64DFR0_EL1_Type := (BitVec 64)

abbrev ID_AA64ISAR1_EL1_Type := (BitVec 64)

abbrev ID_AA64MMFR1_EL1_Type := (BitVec 64)

abbrev ID_AA64MMFR4_EL1_Type := (BitVec 64)

abbrev ID_AA64PFR2_EL1_Type := (BitVec 64)

abbrev ID_DFR0_EL1_Type := (BitVec 64)

abbrev ID_DFR1_Type := (BitVec 32)

abbrev ID_ISAR1_EL1_Type := (BitVec 64)

abbrev ID_ISAR2_Type := (BitVec 32)

abbrev ID_ISAR4_EL1_Type := (BitVec 64)

abbrev ID_ISAR5_Type := (BitVec 32)

abbrev ID_MMFR0_EL1_Type := (BitVec 64)

abbrev ID_MMFR1_Type := (BitVec 32)

abbrev ID_MMFR3_EL1_Type := (BitVec 64)

abbrev ID_MMFR4_Type := (BitVec 32)

abbrev ID_PFR0_EL1_Type := (BitVec 64)

abbrev ID_PFR1_Type := (BitVec 32)

abbrev IFSR32_EL2_Type := (BitVec 64)

abbrev ISR_Type := (BitVec 32)

abbrev LORID_EL1_Type := (BitVec 64)

abbrev MAIR0_Type := (BitVec 32)

abbrev MAIR2_EL2_Type := (BitVec 64)

abbrev MAIR_EL1_Type := (BitVec 64)

abbrev MDCCINT_EL1_Type := (BitVec 64)

abbrev MDCR_EL3_Type := (BitVec 64)

abbrev MDSELR_EL1_Type := (BitVec 64)

abbrev MECID_A1_EL2_Type := (BitVec 64)

abbrev MECID_RL_A_EL3_Type := (BitVec 64)

abbrev MIDR_Type := (BitVec 32)

abbrev MPAM2_EL2_Type := (BitVec 64)

abbrev MPAMIDR_EL1_Type := (BitVec 64)

abbrev MPAMVPM1_EL2_Type := (BitVec 64)

abbrev MPAMVPM4_EL2_Type := (BitVec 64)

abbrev MPAMVPM7_EL2_Type := (BitVec 64)

abbrev MPIDR_Type := (BitVec 32)

abbrev MVFR0_Type := (BitVec 32)

abbrev MVFR2_EL1_Type := (BitVec 64)

abbrev NSACR_Type := (BitVec 32)

abbrev OSLAR_EL1_Type := (BitVec 64)

abbrev PAR_Type := (BitVec 64)

abbrev PIRE0_EL1_Type := (BitVec 64)

abbrev PIR_EL2_Type := (BitVec 64)

abbrev PMBIDR_EL1_Type := (BitVec 64)

abbrev PMBSR_EL1_Type := (BitVec 64)

abbrev PMCCNTR_EL0_Type := (BitVec 64)

abbrev PMCEID0_EL0_Type := (BitVec 64)

abbrev PMCEID1_Type := (BitVec 32)

abbrev PMCFGR_Type := (BitVec 64)

abbrev PMCIDR1_Type := (BitVec 32)

abbrev PMCNTENCLR_EL0_Type := (BitVec 64)

abbrev PMCNTENSET_Type := (BitVec 32)

abbrev PMCR_Type := (BitVec 32)

abbrev PMECR_EL1_Type := (BitVec 64)

abbrev PMEVTYPER_Type := (BitVec 32)

abbrev PMICNTR_EL0_Type := (BitVec 64)

abbrev PMINTENCLR_EL1_Type := (BitVec 64)

abbrev PMINTENSET_Type := (BitVec 32)

abbrev PMLAR_Type := (BitVec 32)

abbrev PMMIR_Type := (BitVec 32)

abbrev PMOVSSET_EL0_Type := (BitVec 64)

abbrev PMPCSCTL_Type := (BitVec 64)

abbrev PMPIDR1_Type := (BitVec 32)

abbrev PMPIDR4_Type := (BitVec 32)

abbrev PMSDSFR_EL1_Type := (BitVec 64)

abbrev PMSEVFR_EL1_Type := (BitVec 64)

abbrev PMSIDR_EL1_Type := (BitVec 64)

abbrev PMSNEVFR_EL1_Type := (BitVec 64)

abbrev PMSWINC_Type := (BitVec 32)

abbrev PMUSERENR_Type := (BitVec 32)

abbrev PMXEVCNTR_EL0_Type := (BitVec 64)

abbrev POR_EL1_Type := (BitVec 64)

abbrev PRRR_Type := (BitVec 32)

abbrev RGSR_EL1_Type := (BitVec 64)

abbrev RMR_EL3_Type := (BitVec 64)

abbrev RNDR_Type := (BitVec 64)

abbrev RVBAR_EL3_Type := (BitVec 64)

abbrev S2PIRType := (BitVec 64)

abbrev SCRType := (BitVec 64)

abbrev SCTLR2_EL1_Type := (BitVec 64)

abbrev SCTLRType := (BitVec 64)

abbrev SCTLR_EL3_Type := (BitVec 64)

abbrev SDER32_EL2_Type := (BitVec 64)

abbrev SMCR_EL1_Type := (BitVec 64)

abbrev SMIDR_EL1_Type := (BitVec 64)

abbrev SPMACCESSR_EL1_Type := (BitVec 64)

abbrev SPMSELR_EL0_Type := (BitVec 64)

abbrev SPSR_EL3_Type := (BitVec 64)

abbrev SPSR_hyp_Type := (BitVec 32)

abbrev SPSR_svc_Type := (BitVec 32)

abbrev TCR2_EL2_Type := (BitVec 64)

abbrev TCR_EL3_Type := (BitVec 64)

abbrev TFSR_EL2_Type := (BitVec 64)

abbrev TRFCR_EL1_Type := (BitVec 64)

abbrev TTBCR2_Type := (BitVec 32)

abbrev TTBR0_EL2_Type := (BitVec 128)

abbrev TTBR1_EL1_Type := (BitVec 128)

abbrev VDFSR_Type := (BitVec 32)

abbrev VMECID_A_EL2_Type := (BitVec 64)

abbrev VMPIDR_Type := (BitVec 32)

abbrev VPIDR_Type := (BitVec 32)

abbrev VSTTBR_EL2_Type := (BitVec 64)

abbrev VTTBR_EL2_Type := (BitVec 128)

abbrev ZCR_EL2_Type := (BitVec 64)

abbrev PMGtype := (BitVec 8)

abbrev CNTVOFF_EL2_Type := (BitVec 64)

abbrev SP_EL1_Type := (BitVec 64)

abbrev FAR_EL2_Type := (BitVec 64)

abbrev ELR_EL3_Type := (BitVec 64)

abbrev VBAR_Type := (BitVec 32)

abbrev HVBAR_Type := (BitVec 32)

abbrev APIAKeyLo_EL1_Type := (BitVec 64)

abbrev APDAKeyLo_EL1_Type := (BitVec 64)

abbrev APGAKeyLo_EL1_Type := (BitVec 64)

abbrev DBGDEVID2_Type := (BitVec 32)

abbrev FCSEIDR_Type := (BitVec 32)

abbrev ID_AFR0_EL1_Type := (BitVec 64)

abbrev DBGDTRTX_EL0_Type := (BitVec 64)

abbrev OSDTRRX_EL1_Type := (BitVec 64)

abbrev ICC_AP0R_EL1_Type := (BitVec 64)

abbrev ACTLR_EL2_Type := (BitVec 64)

abbrev AMAIR2_EL2_Type := (BitVec 64)

abbrev AFSR0_EL1_Type := (BitVec 64)

abbrev AMAIR_EL2_Type := (BitVec 64)

abbrev AMAIR_EL1_Type := (BitVec 64)

abbrev TPIDR_EL0_Type := (BitVec 64)

abbrev AFSR0_EL2_Type := (BitVec 64)

abbrev AMEVCNTVOFF1_EL2_Type := (BitVec 64)

abbrev ERXPFGF_EL1_Type := (BitVec 64)

abbrev ERXFR_EL1_Type := (BitVec 64)

abbrev AIFSR_Type := (BitVec 32)

abbrev ICV_AP0R_Type := (BitVec 32)

abbrev REVIDR_Type := (BitVec 32)

abbrev AMAIR0_Type := (BitVec 32)

abbrev CNTFRQ_Type := (BitVec 32)

abbrev ICC_AP0R_Type := (BitVec 32)

abbrev ERXFR2_Type := (BitVec 32)

abbrev ERXMISC0_Type := (BitVec 32)

abbrev ERXCTLR_Type := (BitVec 32)

abbrev ERXMISC7_Type := (BitVec 32)

/-- Register bank of type `(BitVec 32)` (406 registers). -/
inductive Bank_BitVec_32 : Type where
  | _HACTLR2
  | _ERXSTATUS
  | _ERXMISC3
  | _ERXMISC7
  | _ERXADDR2
  | _ERXMISC4
  | _ERXMISC6
  | _ERXCTLR
  | _ERXMISC1
  | _ERXCTLR2
  | _ERXMISC5
  | _ERXMISC0
  | _ERXADDR
  | _ERXFR
  | _ERXMISC2
  | _ERXFR2
  | _AMAIR1_NS
  | AMAIR1_S
  | _DBGDTRTXint
  | _HTPIDR
  | _DBGDTRRXint
  | _TPIDRPRW_NS
  | TPIDRPRW_S
  | _HAIFSR
  | _HAMAIR1
  | _ACTLR2_NS
  | ACTLR2_S
  | _DBGOSECCR
  | _PMINTENSET
  | _CNTFRQ
  | _HADFSR
  | _AIDR
  | _HAMAIR0
  | _AMAIR0_NS
  | AMAIR0_S
  | _DBGDTRRXext
  | DBGOSLAR
  | _ACTLR_NS
  | ACTLR_S
  | _DBGDTRTXext
  | _TPIDRURO_NS
  | TPIDRURO_S
  | _REVIDR
  | _ADFSR_NS
  | ADFSR_S
  | _TPIDRURW_NS
  | TPIDRURW_S
  | TCMTR
  | _HACTLR
  | _HACR
  | _AIFSR_NS
  | AIFSR_S
  | _PMOVSSET
  | DACR_S
  | _DACR_NS
  | _HMAIR1
  | _HMAIR0
  | _MAIR1_S
  | _MAIR1_NS
  | _MAIR0_S
  | _MAIR0_NS
  | __CNTbase_frequency
  | GICD_TYPER
  | EDDEVARCH
  | CTIDEVARCH
  | CNTFID0
  | CFG_MPIDR
  | AMIIDR
  | AMDEVARCH
  | _PMCEID3
  | _PMCEID2
  | _PMCEID1
  | _PMCEID0
  | _NMRR_NS
  | NMRR_S
  | _MVFR1
  | _MVFR0
  | _MIDR
  | _ID_PFR1
  | _ID_PFR0
  | _ID_MMFR4
  | _ID_MMFR3
  | _ID_MMFR2
  | _ID_MMFR1
  | _ID_MMFR0
  | _ID_ISAR6
  | _ID_ISAR4
  | _ID_ISAR3
  | _ID_ISAR2
  | _ID_ISAR1
  | _ID_DFR0
  | _CLIDR
  | TLBTR
  | FPSID
  | DBGDEVID
  | _VTCR
  | _VPIDR
  | _VMPIDR
  | _TTBCR2_NS
  | TTBCR2_S
  | _TRFCR
  | _RMR
  | _PRRR_NS
  | PRRR_S
  | _PMUSERENR
  | _PMSWINC
  | _PMSELR
  | _MVFR2
  | _MPIDR
  | _ISR
  | _ID_PFR2
  | _ID_MMFR5
  | _ID_ISAR5
  | _ID_ISAR0
  | _ID_DFR1
  | _ID_AFR0
  | _ICV_RPR
  | _ICV_PMR
  | _ICV_IGRPEN1
  | _ICV_IGRPEN0
  | _ICV_IAR1
  | _ICV_IAR0
  | _ICV_HPPIR1
  | _ICV_HPPIR0
  | _ICV_EOIR1
  | _ICV_EOIR0
  | _ICV_DIR
  | _ICV_CTLR
  | _ICV_BPR1
  | _ICV_BPR0
  | _ICH_VTR
  | _ICH_VMCR
  | _ICH_MISR
  | _ICH_HCR
  | _ICH_ELRSR
  | _ICH_EISR
  | _ICC_SRE_S
  | _ICC_SRE_NS
  | _ICC_RPR
  | _ICC_PMR
  | _ICC_IGRPEN1_S
  | _ICC_IGRPEN1_NS
  | _ICC_IGRPEN0
  | _ICC_IAR1
  | _ICC_IAR0
  | _ICC_HSRE
  | _ICC_HPPIR1
  | _ICC_HPPIR0
  | _ICC_EOIR1
  | _ICC_EOIR0
  | _ICC_DIR
  | _ICC_CTLR_S
  | _ICC_CTLR_NS
  | _ICC_BPR1_S
  | _ICC_BPR1_NS
  | _ICC_BPR0
  | _HTRFCR
  | _HTCR
  | _HSTR
  | _HRMR
  | _ERRSELR
  | _ERRIDR
  | _DBGVCR
  | _DBGDCCINT
  | _DBGCLAIMSET
  | _DBGCLAIMCLR
  | _DBGAUTHSTATUS
  | _CTR
  | _CSSELR_NS
  | CSSELR_S
  | _CNTV_CTL
  | _CNTHV_CTL
  | _CNTHVS_CTL
  | _CNTHPS_CTL
  | _CNTHCTL
  | _CCSIDR
  | _CCSIDR2
  | _AMUSERENR
  | _AMCR
  | _AMCNTENSET1
  | _AMCNTENSET0
  | _AMCNTENCLR1
  | _AMCNTENCLR0
  | _AMCGCR
  | _AMCFGR
  | PMVIDSR
  | PMPIDR4
  | PMPIDR3
  | PMPIDR2
  | PMPIDR1
  | PMPIDR0
  | PMMIR
  | PMLSR
  | PMLAR
  | PMITCTRL
  | PMDEVTYPE
  | PMDEVID
  | PMCIDR3
  | PMCIDR2
  | PMCIDR1
  | PMCIDR0
  | PMCGCR0
  | PMAUTHSTATUS
  | JOSCR
  | JMCR
  | JIDR
  | ICC_MSRE
  | ICC_MGRPEN1
  | ICC_MCTLR
  | GITS_STATUSR
  | GITS_PARTIDR
  | GITS_MPIDR
  | GITS_MPAMIDR
  | GITS_IIDR
  | GITS_CTLR
  | GICV_STATUSR
  | GICV_RPR
  | GICV_PMR
  | GICV_IAR
  | GICV_HPPIR
  | GICV_EOIR
  | GICV_DIR
  | GICV_CTLR
  | GICV_BPR
  | GICV_AIAR
  | GICV_AHPPIR
  | GICV_AEOIR
  | GICV_ABPR
  | GICR_WAKER
  | GICR_VSGIR
  | GICR_VSGIPENDR
  | GICR_SYNCR
  | GICR_STATUSR
  | GICR_PARTIDR
  | GICR_MPAMIDR
  | GICR_ISENABLER0
  | GICR_INMIR0
  | GICR_IIDR
  | GICR_CTLR
  | GICM_TYPER
  | GICM_SETSPI_SR
  | GICM_SETSPI_NSR
  | GICM_IIDR
  | GICM_CLRSPI_SR
  | GICM_CLRSPI_NSR
  | GICH_VTR
  | GICH_VMCR
  | GICH_MISR
  | GICH_HCR
  | GICH_ELRSR
  | GICH_EISR
  | GICD_TYPER2
  | GICD_STATUSR
  | GICD_SGIR
  | GICD_SETSPI_SR
  | GICD_SETSPI_NSR
  | GICD_IIDR
  | GICD_CTLR
  | GICD_CLRSPI_SR
  | GICD_CLRSPI_NSR
  | GICC_STATUSR
  | GICC_RPR
  | GICC_PMR
  | GICC_IAR
  | GICC_HPPIR
  | GICC_EOIR
  | GICC_DIR
  | GICC_BPR
  | GICC_AIAR
  | GICC_AHPPIR
  | GICC_AEOIR
  | GICC_ABPR
  | FCSEIDR
  | EDVIDSR
  | EDRCR
  | EDPRSR
  | EDPRCR
  | EDPIDR4
  | EDPIDR3
  | EDPIDR2
  | EDPIDR1
  | EDPIDR0
  | EDLSR
  | EDLAR
  | EDITCTRL
  | EDDEVTYPE
  | EDDEVID2
  | EDDEVID1
  | EDDEVID
  | EDCIDR3
  | EDCIDR2
  | EDCIDR1
  | EDCIDR0
  | DBGWFAR
  | DBGDIDR
  | DBGDEVID2
  | DBGDEVID1
  | CTIPIDR4
  | CTIPIDR3
  | CTIPIDR2
  | CTIPIDR1
  | CTIPIDR0
  | CTILSR
  | CTILAR
  | CTIITCTRL
  | CTIDEVTYPE
  | CTIDEVID2
  | CTIDEVID1
  | CTIDEVID
  | CTIDEVCTL
  | CTICONTROL
  | CTICIDR3
  | CTICIDR2
  | CTICIDR1
  | CTICIDR0
  | CTIAUTHSTATUS
  | CNTSR
  | CNTNSAR
  | CNTID
  | CNTEL0ACR
  | AMPIDR4
  | AMPIDR3
  | AMPIDR2
  | AMPIDR1
  | AMPIDR0
  | AMDEVTYPE
  | AMCIDR3
  | AMCIDR2
  | AMCIDR1
  | AMCIDR0
  | _VDISR
  | _VDFSR
  | _DISR
  | _EDSCR2
  | _CNTKCTL
  | GICC_CTLR
  | CNTSCR
  | CNTCR
  | CNTP_CTL_S
  | _CNTP_CTL_NS
  | _CNTHP_CTL
  | _FPEXC
  | _IFAR_S
  | _IFAR_NS
  | _HCR2
  | _DBGDSCRext
  | _DBGDSCRint
  | IFSR_S
  | _IFSR_NS
  | DFSR_S
  | _DFSR_NS
  | _DFAR_S
  | _DFAR_NS
  | MVBAR
  | _HVBAR
  | _ELR_hyp
  | _HSR
  | _HPFAR
  | _HIFAR
  | _HDFAR
  | CONTEXTIDR_S
  | _CONTEXTIDR_NS
  | TTBCR_S
  | _TTBCR_NS
  | VBAR_S
  | _VBAR_NS
  | EDESR
  | _EDECCR
  | _SPSR_svc
  | SPSR_mon
  | _SPSR_hyp
  | SCTLR_S
  | _SCTLR_NS
  | _HSCTLR
  | _HCR
  | _DBGOSLSR
  | _DBGPRCR
  | _DBGOSDLR
  | NSACR
  | _HCPTR
  | _CPACR
  | _DSPSR2
  | _DSPSR
  | _DLR
  | EDECR
  | _SDER
  | SDCR
  | _PMCNTENSET
  | _PMCCFILTR
  | _PMOVSR
  | _PMINTENCLR
  | _PMCR
  | _PMCNTENCLR
  | _EDSCR
  | _HDCR
  | RVBAR
  | _FPSCR
  | SCR
  | LR_mon
  | SP_mon
  | __ThisInstr
  | SPESampleContextEL2
  | SPESampleContextEL1
  | _DormantCtlReg
  | _ConfigReg
  | __trcclaim_tags
  deriving DecidableEq

