/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAgreement
public import IsaWitness.ModelIface.Step.ConcreteSystemWriteScopeDefs
import IsaWitness.ModelIface.Step.ConcreteSystemWriteScopeDefs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemWriteScope
open IsaWitness.Std IsaWitness.Std.UserView
open Lean Elab Tactic Meta
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
@[expose] public section

def group3 : List Loc :=
  [.bBitVec_32 .CNTSR,
   .bBitVec_64 .CNTVOFF_EL2,
   .bBitVec_64 .CNTV_CTL_EL0,
   .bBitVec_64 .CNTV_TVAL_EL0,
   .bBitVec_64 .CONTEXTIDR_EL1,
   .bBitVec_64 .CONTEXTIDR_EL2,
   .bBitVec_64 .CPACR_EL1,
   .bBitVec_64 .CPTR_EL2,
   .bBitVec_64 .CPTR_EL3,
   .bInt .CPTR_EL3_ESM_VALUE,
   .bInt .CPTR_EL3_EZ_VALUE,
   .bBitVec_64 .CSSELR_EL1,
   .bBitVec_32 .CSSELR_S,
   .bBitVec_32 .CTIAUTHSTATUS,
   .bBitVec_32 .CTICIDR0,
   .bBitVec_32 .CTICIDR1,
   .bBitVec_32 .CTICIDR2,
   .bBitVec_32 .CTICIDR3,
   .bBitVec_32 .CTICONTROL,
   .bBitVec_32 .CTIDEVARCH,
   .bBitVec_32 .CTIDEVCTL,
   .bBitVec_32 .CTIDEVID,
   .bBitVec_32 .CTIDEVID1,
   .bBitVec_32 .CTIDEVID2]

def group4 : List Loc :=
  [.bBitVec_32 .CTIDEVTYPE,
   .bBitVec_32 .CTIITCTRL,
   .bBitVec_32 .CTILAR,
   .bBitVec_32 .CTILSR,
   .bBitVec_32 .CTIPIDR0,
   .bBitVec_32 .CTIPIDR1,
   .bBitVec_32 .CTIPIDR2,
   .bBitVec_32 .CTIPIDR3,
   .bBitVec_32 .CTIPIDR4,
   .bBitVec_64 .CTR_EL0,
   .bBitVec_64 .DACR32_EL2,
   .bBitVec_64 .DBGAUTHSTATUS_EL1,
   .bVector_BitVec_64_64 .DBGBCR_EL1,
   .bVector_BitVec_64_64 .DBGBVR_EL1,
   .bBitVec_64 .DBGCLAIMCLR_EL1,
   .bBitVec_64 .DBGCLAIMSET_EL1,
   .bBitVec_32 .DBGDEVID,
   .bBitVec_32 .DBGDEVID1,
   .bBitVec_32 .DBGDEVID2,
   .bBitVec_32 .DBGDIDR,
   .bBitVec_64 .DBGDSAR,
   .bBitVec_64 .DBGDTRRX_EL0,
   .bBitVec_64 .DBGDTRTX_EL0,
   .bBitVec_64 .DBGPRCR_EL1]

def group5 : List Loc :=
  [.bBitVec_64 .DBGVCR32_EL2,
   .bVector_BitVec_64_64 .DBGWCR_EL1,
   .bBitVec_32 .DBGWFAR,
   .bVector_BitVec_64_64 .DBGWVR_EL1,
   .bBitVec_64 .DCZID_EL0,
   .bBitVec_32 .DFSR_S,
   .bBitVec_64 .DISR_EL1,
   .bBitVec_64 .DLR_EL0,
   .bBitVec_64 .DSPSR_EL0,
   .bBitVec_64 .EDAA32PFR,
   .bBitVec_32 .EDCIDR0,
   .bBitVec_32 .EDCIDR1,
   .bBitVec_32 .EDCIDR2,
   .bBitVec_32 .EDCIDR3,
   .bBitVec_32 .EDDEVARCH,
   .bBitVec_32 .EDDEVID,
   .bBitVec_32 .EDDEVID1,
   .bBitVec_32 .EDDEVID2,
   .bBitVec_32 .EDDEVTYPE,
   .bBitVec_64 .EDDFR,
   .bBitVec_64 .EDDFR1,
   .bBitVec_32 .EDECR,
   .bBitVec_32 .EDESR,
   .bBitVec_64 .EDHSR]

def group21 : List Loc :=
  [.bBitVec_32 .GICV_STATUSR,
   .bBitVec_64 .GITS_CBASER,
   .bBitVec_64 .GITS_CREADR,
   .bBitVec_32 .GITS_CTLR,
   .bBitVec_64 .GITS_CWRITER,
   .bBitVec_32 .GITS_IIDR,
   .bBitVec_32 .GITS_MPAMIDR,
   .bBitVec_32 .GITS_MPIDR,
   .bBitVec_32 .GITS_PARTIDR,
   .bBitVec_64 .GITS_SGIR,
   .bBitVec_32 .GITS_STATUSR,
   .bBitVec_64 .GITS_TYPER,
   .bBitVec_64 .GMID_EL1,
   .bBitVec_64 .GPCCR_EL3,
   .bBitVec_64 .GPTBR_EL3,
   .bBitVec_64 .HAFGRTR_EL2,
   .bBitVec_64 .HCRX_EL2,
   .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .HDFGRTR2_EL2,
   .bBitVec_64 .HDFGRTR_EL2,
   .bBitVec_64 .HDFGWTR2_EL2,
   .bBitVec_64 .HDFGWTR_EL2,
   .bBitVec_64 .HFGITR2_EL2,
   .bBitVec_64 .HFGITR_EL2]

def group22 : List Loc :=
  [.bBitVec_64 .HFGRTR2_EL2,
   .bBitVec_64 .HFGRTR_EL2,
   .bBitVec_64 .HFGWTR2_EL2,
   .bBitVec_64 .HFGWTR_EL2,
   .bBitVec_64 .HPFAR_EL2,
   .bBitVec_64 .HSTR_EL2,
   .bBitVec_64 .HTTBR,
   .bVector_BitVec_64_4 .ICC_AP0R_EL1,
   .bVector_BitVec_64_4 .ICC_AP1R_EL1_NS,
   .bVector_BitVec_64_4 .ICC_AP1R_EL1_S,
   .bBitVec_64 .ICC_ASGI1R_EL1,
   .bBitVec_64 .ICC_BPR0_EL1,
   .bBitVec_64 .ICC_BPR1_EL1_NS,
   .bBitVec_64 .ICC_BPR1_EL1_S,
   .bBitVec_64 .ICC_CTLR_EL1_NS,
   .bBitVec_64 .ICC_CTLR_EL1_S,
   .bBitVec_64 .ICC_CTLR_EL3,
   .bBitVec_64 .ICC_DIR_EL1,
   .bBitVec_64 .ICC_EOIR0_EL1,
   .bBitVec_64 .ICC_EOIR1_EL1,
   .bBitVec_64 .ICC_HPPIR0_EL1,
   .bBitVec_64 .ICC_HPPIR1_EL1,
   .bBitVec_64 .ICC_IAR0_EL1,
   .bBitVec_64 .ICC_IAR1_EL1]

def group26 : List Loc :=
  [.bBitVec_64 .ID_MMFR3_EL1,
   .bBitVec_64 .ID_MMFR4_EL1,
   .bBitVec_64 .ID_MMFR5_EL1,
   .bBitVec_64 .ID_PFR0_EL1,
   .bBitVec_64 .ID_PFR1_EL1,
   .bBitVec_64 .ID_PFR2_EL1,
   .bBitVec_64 .IFSR32_EL2,
   .bBitVec_32 .IFSR_S,
   .bBitVec_64 .ISR_EL1,
   .bBitVec_32 .JIDR,
   .bBitVec_32 .JMCR,
   .bBitVec_32 .JOSCR,
   .bBitVec_64 .LORC_EL1,
   .bBitVec_64 .LOREA_EL1,
   .bBitVec_64 .LORID_EL1,
   .bBitVec_64 .LORN_EL1,
   .bBitVec_64 .LORSA_EL1,
   .bBitVec_64 .MAIR2_EL1,
   .bBitVec_64 .MAIR2_EL2,
   .bBitVec_64 .MAIR2_EL3,
   .bBitVec_64 .MAIR_EL1,
   .bBitVec_64 .MAIR_EL2,
   .bBitVec_64 .MAIR_EL3,
   .bBitVec_64 .MDCCINT_EL1]

def group27 : List Loc :=
  [.bBitVec_64 .MDCCSR_EL0,
   .bBitVec_64 .MDCR_EL2,
   .bBitVec_64 .MDCR_EL3,
   .bBitVec_64 .MDRAR_EL1,
   .bBitVec_64 .MDSCR_EL1,
   .bBitVec_64 .MDSELR_EL1,
   .bBitVec_64 .MECIDR_EL2,
   .bBitVec_64 .MECID_A0_EL2,
   .bBitVec_64 .MECID_A1_EL2,
   .bBitVec_64 .MECID_P0_EL2,
   .bBitVec_64 .MECID_P1_EL2,
   .bBitVec_64 .MECID_RL_A_EL3,
   .bBitVec_64 .MFAR_EL3,
   .bBitVec_64 .MIDR_EL1,
   .bBitVec_64 .MPAM0_EL1,
   .bBitVec_64 .MPAM2_EL2,
   .bBitVec_64 .MPAMHCR_EL2,
   .bBitVec_64 .MPAMIDR_EL1,
   .bBitVec_64 .MPAMSM_EL1,
   .bBitVec_64 .MPAMVPMV_EL2,
   .bBitVec_64 .MPIDR_EL1,
   .bBitVec_32 .MVBAR,
   .bBitVec_64 .MVFR0_EL1,
   .bBitVec_64 .MVFR1_EL1]

def group28 : List Loc :=
  [.bBitVec_64 .MVFR2_EL1,
   .bBitVec_32 .NMRR_S,
   .bBitVec_32 .NSACR,
   .bInt .NUM_AMU_CG0_MONITORS,
   .bInt .NUM_AMU_CG1_MONITORS,
   .bInt .NUM_AMU_COUNTER_GROUPS,
   .bInt .NUM_BRBE_RECORDS,
   .bInt .NUM_BREAKPOINTS,
   .bInt .NUM_GIC_LIST_REGS,
   .bInt .NUM_GIC_PREEMPTION_BITS,
   .bInt .NUM_GIC_PRIORITY_BITS,
   .bInt .NUM_PMU_COUNTERS,
   .bInt .NUM_WATCHPOINTS,
   .bBitVec_64 .OSDLR_EL1,
   .bBitVec_64 .OSDTRRX_EL1,
   .bBitVec_64 .OSDTRTX_EL1,
   .bBitVec_64 .OSECCR_EL1,
   .bBitVec_64 .OSLAR_EL1,
   .bBitVec_64 .OSLSR_EL1,
   .bBitVec_64 .PAR_NS,
   .bBitVec_64 .PAR_S,
   .bBitVec_64 .PFAR_EL1,
   .bBitVec_64 .PFAR_EL2,
   .bBitVec_64 .PIRE0_EL1]

def group29 : List Loc :=
  [.bBitVec_64 .PIRE0_EL2,
   .bBitVec_64 .PIR_EL1,
   .bBitVec_64 .PIR_EL2,
   .bBitVec_64 .PIR_EL3,
   .bBitVec_32 .PMAUTHSTATUS,
   .bBitVec_64 .PMBIDR_EL1,
   .bBitVec_64 .PMBLIMITR_EL1,
   .bBitVec_64 .PMBSR_EL1,
   .bBitVec_64 .PMCCFILTR_EL0,
   .bBitVec_64 .PMCEID0_EL0,
   .bBitVec_64 .PMCEID1_EL0,
   .bBitVec_64 .PMCFGR,
   .bBitVec_32 .PMCGCR0,
   .bBitVec_32 .PMCIDR0,
   .bBitVec_32 .PMCIDR1,
   .bBitVec_32 .PMCIDR2,
   .bBitVec_32 .PMCIDR3,
   .bBitVec_64 .PMCNTENCLR_EL0,
   .bBitVec_64 .PMCNTENSET_EL0,
   .bBitVec_64 .PMCR_EL0,
   .bBitVec_32 .PMDEVID,
   .bBitVec_32 .PMDEVTYPE,
   .bBitVec_64 .PMECR_EL1,
   .bVector_BitVec_64_32 .PMEVCNTR_EL0]

def group32 : List Loc :=
  [.bBitVec_64 .RVBAR_EL3,
   .bVector_BitVec_64_64 .Records_INF,
   .bVector_BitVec_64_64 .Records_SRC,
   .bVector_BitVec_64_64 .Records_TGT,
   .bBitVec_32 .SCR,
   .bBitVec_64 .SCR_EL3,
   .bBitVec_64 .SCTLR2_EL1,
   .bBitVec_64 .SCTLR2_EL2,
   .bBitVec_64 .SCTLR2_EL3,
   .bBitVec_64 .SCTLR_EL1,
   .bBitVec_64 .SCTLR_EL2,
   .bBitVec_64 .SCTLR_EL3,
   .bBitVec_32 .SCTLR_S,
   .bBitVec_32 .SDCR,
   .bBitVec_64 .SDER32_EL2,
   .bBitVec_64 .SMCR_EL1,
   .bBitVec_64 .SMCR_EL2,
   .bBitVec_64 .SMCR_EL3,
   .bInt .SMCR_EL3_LEN_VALUE,
   .bBitVec_64 .SMIDR_EL1,
   .bBitVec_64 .SMPRI_EL1,
   .bBitVec_64 .SPMACCESSR_EL1,
   .bBitVec_64 .SPMACCESSR_EL2,
   .bBitVec_64 .SPMACCESSR_EL3]

def group33 : List Loc :=
  [.bBitVec_64 .SPMSELR_EL0,
   .bBitVec_64 .SPSR_EL1,
   .bBitVec_64 .SPSR_EL2,
   .bBitVec_64 .SPSR_EL3,
   .bBitVec_64 .SPSR_abt,
   .bBitVec_64 .SPSR_fiq,
   .bBitVec_64 .SPSR_irq,
   .bBitVec_64 .SPSR_und,
   .bBitVec_64 .TCR2_EL1,
   .bBitVec_64 .TCR2_EL2,
   .bBitVec_64 .TCR_EL1,
   .bBitVec_64 .TCR_EL2,
   .bBitVec_64 .TCR_EL3,
   .bBitVec_64 .TFSRE0_EL1,
   .bBitVec_64 .TFSR_EL1,
   .bBitVec_64 .TFSR_EL2,
   .bBitVec_64 .TFSR_EL3,
   .bBitVec_32 .TLBTR,
   .bBitVec_64 .TRFCR_EL1,
   .bBitVec_64 .TRFCR_EL2,
   .field .TSTATE,
   .bBitVec_32 .TTBCR2_S,
   .bBitVec_32 .TTBCR_S,
   .bBitVec_64 .TTBR0_EL3]

def group34 : List Loc :=
  [.bBitVec_64 .TTBR0_NS,
   .bBitVec_64 .TTBR0_S,
   .bBitVec_128 .TTBR1_EL2,
   .bBitVec_64 .TTBR1_NS,
   .bBitVec_64 .TTBR1_S,
   .bBitVec_64 .VBAR_EL1,
   .bBitVec_64 .VBAR_EL2,
   .bBitVec_64 .VBAR_EL3,
   .bBitVec_32 .VBAR_S,
   .bBitVec_64 .VDISR_EL2,
   .bBitVec_64 .VMECID_A_EL2,
   .bBitVec_64 .VMECID_P_EL2,
   .bBitVec_64 .VMPIDR_EL2,
   .bBitVec_64 .VNCR_EL2,
   .bBitVec_64 .VPIDR_EL2,
   .bBitVec_64 .VSESR_EL2,
   .bBitVec_64 .VSTCR_EL2,
   .bBitVec_64 .VSTTBR_EL2,
   .bBitVec_64 .VTCR_EL2,
   .bBitVec_64 .VTTBR,
   .field .VariantImplemented,
   .bBitVec_64 .ZCR_EL1,
   .bBitVec_64 .ZCR_EL2,
   .bBitVec_64 .ZCR_EL3]

def group36 : List Loc :=
  [.bBitVec_32 ._CTR,
   .bBitVec_32 ._ConfigReg,
   .bBitVec_32 ._DBGAUTHSTATUS,
   .bBitVec_32 ._DBGCLAIMCLR,
   .bBitVec_32 ._DBGCLAIMSET,
   .bBitVec_32 ._DBGDCCINT,
   .bBitVec_64 ._DBGDRAR,
   .bBitVec_32 ._DBGDSCRext,
   .bBitVec_32 ._DBGDSCRint,
   .bBitVec_64 ._DBGDTR_EL0,
   .bBitVec_32 ._DBGOSDLR,
   .bBitVec_32 ._DBGOSLSR,
   .bBitVec_32 ._DBGPRCR,
   .bBitVec_32 ._DBGVCR,
   .bBitVec_32 ._DFSR_NS,
   .bBitVec_32 ._DISR,
   .bBitVec_32 ._DSPSR2,
   .bBitVec_32 ._EDECCR,
   .bBitVec_32 ._EDSCR,
   .bBitVec_32 ._EDSCR2,
   .bBitVec_32 ._ERRIDR,
   .bBitVec_32 ._ERRSELR,
   .bBitVec_32 ._FPEXC,
   .bBitVec_32 ._FPSCR]

def group40 : List Loc :=
  [.bBitVec_32 ._ID_PFR2,
   .bBitVec_32 ._IFSR_NS,
   .bBitVec_32 ._ISR,
   .bBitVec_32 ._MIDR,
   .bBitVec_64 ._MPAM1_EL1,
   .bBitVec_64 ._MPAM3_EL3,
   .bBitVec_32 ._MPIDR,
   .bBitVec_32 ._MVFR0,
   .bBitVec_32 ._MVFR1,
   .bBitVec_32 ._MVFR2,
   .bBitVec_32 ._NMRR_NS,
   .bBitVec_128 ._PAR_EL1,
   .field ._PC,
   .bBitVec_32 ._PMCCFILTR,
   .bBitVec_64 ._PMCNTEN,
   .bBitVec_32 ._PMCR,
   .bBitVec_64 ._PMINTEN,
   .bBitVec_64 ._PMOVS,
   .bBitVec_32 ._PMSELR,
   .bBitVec_32 ._PMSWINC,
   .bBitVec_32 ._PMUSERENR,
   .bBitVec_32 ._PRRR_NS,
   .bBitVec_32 ._RMR,
   .bBitVec_32 ._SCTLR_NS]

def group41 : List Loc :=
  [.bBitVec_32 ._SDER,
   .bBitVec_64 ._SDER32_EL3,
   .bBitVec_32 ._SPSR_svc,
   .bBitVec_32 ._TRFCR,
   .bBitVec_32 ._TTBCR2_NS,
   .bBitVec_32 ._TTBCR_NS,
   .bBitVec_128 ._TTBR0_EL1,
   .bBitVec_128 ._TTBR0_EL2,
   .bBitVec_128 ._TTBR1_EL1,
   .bBitVec_32 ._VBAR_NS,
   .bBitVec_32 ._VDFSR,
   .bBitVec_32 ._VDISR,
   .bBitVec_32 ._VMPIDR,
   .bBitVec_32 ._VPIDR,
   .bBitVec_32 ._VTCR,
   .bBitVec_128 ._VTTBR_EL2,
   .field ._ZA,
   .bBitVec_32 .__CNTbase_frequency,
   .bInt .__block_bbm_implemented,
   .bInt .__dczid_log2_block_size,
   .bBool .__empam_force_ns_implemented,
   .bBool .__empam_sdeflt_implemented,
   .bBool .__empam_tidr_implemented,
   .bBitVec_4 .__exclusive_granule_size]

def group42 : List Loc :=
  [.bBool .__feat_rpres,
   .bBitVec_16 .__g1_activity_monitor_implemented,
   .bBitVec_16 .__g1_activity_monitor_offset_implemented,
   .bInt .__gmid_log2_block_size,
   .bBool .__ignore_rvbar_in_aarch32,
   .bInt .__max_implemented_smeveclen,
   .bInt .__max_implemented_sveveclen,
   .bBitVec_4 .__mecid_width,
   .bBitVec_4 .__mpam_frac,
   .bBool .__mpam_has_altsp,
   .bBool .__mpam_has_hcr,
   .bBitVec_4 .__mpam_major,
   .bBitVec_16 .__mpam_partid_max,
   .bBitVec_8 .__mpam_pmg_max,
   .field .__mpam_vpmr_max,
   .bInt .__num_ctx_breakpoints,
   .bBitVec_4 .__rme_l0gptsz,
   .bInt .__supported_pa_size,
   .bInt .__supported_va_size,
   .bBitVec_32 .__trcclaim_tags,
   .bBool .v8Ap0_IMPLEMENTED,
   .bBool .v8Ap1_IMPLEMENTED,
   .bBool .v8Ap2_IMPLEMENTED,
   .bBool .v8Ap3_IMPLEMENTED]

@[expose] def direct : List Loc :=
  group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9
      ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++
          group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++
              group26 ++ group27 ++ group28 ++ group29 ++ group30 ++ group31 ++ group32 ++ group33
                  ++ group34 ++ group35 ++ group36 ++ group37 ++ group38 ++ group39 ++ group40 ++
                      group41 ++ group42 ++ group43

private theorem inGroup0 {l : Loc} (h : l ∈ group0) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _
                                     (List.mem_append_left _
                                      (List.mem_append_left _
                                       (List.mem_append_left _
                                        (List.mem_append_left _
                                         (List.mem_append_left _
                                          (List.mem_append_left _
                                           (List.mem_append_left _
                                            (List.mem_append_left _ (List.mem_append_left _ (h)))))))))))))))))))))))))))))))))))))))))))
theorem named_ACCDATA_EL1 : .bBitVec_64 .ACCDATA_EL1 ∈ direct := inGroup0 (by decide)
theorem named_AMCFGR_EL0 : .bBitVec_64 .AMCFGR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCG1IDR_EL0 : .bBitVec_64 .AMCG1IDR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCGCR_EL0 : .bBitVec_64 .AMCGCR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCIDR0 : .bBitVec_32 .AMCIDR0 ∈ direct := inGroup0 (by decide)
theorem named_AMCIDR1 : .bBitVec_32 .AMCIDR1 ∈ direct := inGroup0 (by decide)
theorem named_AMCIDR2 : .bBitVec_32 .AMCIDR2 ∈ direct := inGroup0 (by decide)
theorem named_AMCIDR3 : .bBitVec_32 .AMCIDR3 ∈ direct := inGroup0 (by decide)
theorem named_AMCNTENCLR0_EL0 : .bBitVec_64 .AMCNTENCLR0_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCNTENCLR1_EL0 : .bBitVec_64 .AMCNTENCLR1_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCNTENSET0_EL0 : .bBitVec_64 .AMCNTENSET0_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCNTENSET1_EL0 : .bBitVec_64 .AMCNTENSET1_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCR_EL0 : .bBitVec_64 .AMCR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMDEVARCH : .bBitVec_32 .AMDEVARCH ∈ direct := inGroup0 (by decide)
theorem named_AMDEVTYPE : .bBitVec_32 .AMDEVTYPE ∈ direct := inGroup0 (by decide)
theorem named_AMEVCNTR0 : .bVector_BitVec_64_4 .AMEVCNTR0 ∈ direct := inGroup0 (by decide)
theorem named_AMEVCNTR1_EL0 : .bVector_BitVec_64_16 .AMEVCNTR1_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMEVCNTVOFF0_EL2 : .bVector_BitVec_64_16 .AMEVCNTVOFF0_EL2 ∈ direct :=
  inGroup0 (by decide)
theorem named_AMEVCNTVOFF1_EL2 : .bVector_BitVec_64_16 .AMEVCNTVOFF1_EL2 ∈ direct :=
  inGroup0 (by decide)
theorem named_AMEVTYPER0_EL0 : .bVector_BitVec_64_4 .AMEVTYPER0_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMEVTYPER1_EL0 : .bVector_BitVec_64_16 .AMEVTYPER1_EL0 ∈ direct :=
  inGroup0 (by decide)
theorem named_AMIIDR : .bBitVec_32 .AMIIDR ∈ direct := inGroup0 (by decide)
theorem named_AMPIDR0 : .bBitVec_32 .AMPIDR0 ∈ direct := inGroup0 (by decide)
theorem named_AMPIDR1 : .bBitVec_32 .AMPIDR1 ∈ direct := inGroup0 (by decide)

private theorem inGroup1 {l : Loc} (h : l ∈ group1) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _
                                     (List.mem_append_left _
                                      (List.mem_append_left _
                                       (List.mem_append_left _
                                        (List.mem_append_left _
                                         (List.mem_append_left _
                                          (List.mem_append_left _
                                           (List.mem_append_left _
                                            (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))))))))))))))))))
theorem named_AMPIDR2 : .bBitVec_32 .AMPIDR2 ∈ direct := inGroup1 (by decide)
theorem named_AMPIDR3 : .bBitVec_32 .AMPIDR3 ∈ direct := inGroup1 (by decide)
theorem named_AMPIDR4 : .bBitVec_32 .AMPIDR4 ∈ direct := inGroup1 (by decide)
theorem named_AMUSERENR_EL0 : .bBitVec_64 .AMUSERENR_EL0 ∈ direct := inGroup1 (by decide)
theorem named_BRBCR_EL1 : .bBitVec_64 .BRBCR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBCR_EL2 : .bBitVec_64 .BRBCR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_BRBFCR_EL1 : .bBitVec_64 .BRBFCR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBIDR0_EL1 : .bBitVec_64 .BRBIDR0_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBINFINJ_EL1 : .bBitVec_64 .BRBINFINJ_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBSRCINJ_EL1 : .bBitVec_64 .BRBSRCINJ_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBTGTINJ_EL1 : .bBitVec_64 .BRBTGTINJ_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBTS_EL1 : .bBitVec_64 .BRBTS_EL1 ∈ direct := inGroup1 (by decide)
theorem named_C40_IMPDEF_BOOL_0 : .bBool .C40_IMPDEF_BOOL_0 ∈ direct := inGroup1 (by decide)
theorem named_C40_IMPDEF_BOOL_1 : .bBool .C40_IMPDEF_BOOL_1 ∈ direct := inGroup1 (by decide)
theorem named_C40_IMPDEF_BOOL_11 : .bBool .C40_IMPDEF_BOOL_11 ∈ direct := inGroup1 (by decide)
theorem named_C40_IMPDEF_BOOL_2 : .bBool .C40_IMPDEF_BOOL_2 ∈ direct := inGroup1 (by decide)
theorem named_C40_IMPDEF_BOOL_3 : .bBool .C40_IMPDEF_BOOL_3 ∈ direct := inGroup1 (by decide)
theorem named_C40_IMPDEF_BOOL_4 : .bBool .C40_IMPDEF_BOOL_4 ∈ direct := inGroup1 (by decide)
theorem named_C40_IMPDEF_BOOL_5 : .bBool .C40_IMPDEF_BOOL_5 ∈ direct := inGroup1 (by decide)
theorem named_C40_IMPDEF_BOOL_6 : .bBool .C40_IMPDEF_BOOL_6 ∈ direct := inGroup1 (by decide)
theorem named_C40_IMPDEF_BOOL_9 : .bBool .C40_IMPDEF_BOOL_9 ∈ direct := inGroup1 (by decide)
theorem named_CCSIDR2_EL1 : .bBitVec_64 .CCSIDR2_EL1 ∈ direct := inGroup1 (by decide)
theorem named_CCSIDR_EL1 : .bBitVec_64 .CCSIDR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_CFG_MPIDR : .bBitVec_32 .CFG_MPIDR ∈ direct := inGroup1 (by decide)

private theorem inGroup2 {l : Loc} (h : l ∈ group2) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _
                                     (List.mem_append_left _
                                      (List.mem_append_left _
                                       (List.mem_append_left _
                                        (List.mem_append_left _
                                         (List.mem_append_left _
                                          (List.mem_append_left _
                                           (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))))))))))))))))
theorem named_CFG_RMR_AA64 : .bBitVec_1 .CFG_RMR_AA64 ∈ direct := inGroup2 (by decide)
theorem named_CFG_RVBAR : .bBitVec_64 .CFG_RVBAR ∈ direct := inGroup2 (by decide)
theorem named_CLIDR_EL1 : .bBitVec_64 .CLIDR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_CNTCR : .bBitVec_32 .CNTCR ∈ direct := inGroup2 (by decide)
theorem named_CNTEL0ACR : .bBitVec_32 .CNTEL0ACR ∈ direct := inGroup2 (by decide)
theorem named_CNTFRQ_EL0 : .bBitVec_64 .CNTFRQ_EL0 ∈ direct := inGroup2 (by decide)
theorem named_CNTHCTL_EL2 : .bBitVec_64 .CNTHCTL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHPS_CTL_EL2 : .bBitVec_64 .CNTHPS_CTL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHPS_TVAL_EL2 : .bBitVec_64 .CNTHPS_TVAL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHP_CTL_EL2 : .bBitVec_64 .CNTHP_CTL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHP_TVAL_EL2 : .bBitVec_64 .CNTHP_TVAL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHVS_CTL_EL2 : .bBitVec_64 .CNTHVS_CTL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHVS_TVAL_EL2 : .bBitVec_64 .CNTHVS_TVAL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHV_CTL_EL2 : .bBitVec_64 .CNTHV_CTL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHV_TVAL_EL2 : .bBitVec_64 .CNTHV_TVAL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTID : .bBitVec_32 .CNTID ∈ direct := inGroup2 (by decide)
theorem named_CNTKCTL_EL1 : .bBitVec_64 .CNTKCTL_EL1 ∈ direct := inGroup2 (by decide)
theorem named_CNTNSAR : .bBitVec_32 .CNTNSAR ∈ direct := inGroup2 (by decide)
theorem named_CNTPOFF_EL2 : .bBitVec_64 .CNTPOFF_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTPS_CTL_EL1 : .bBitVec_64 .CNTPS_CTL_EL1 ∈ direct := inGroup2 (by decide)
theorem named_CNTPS_TVAL_EL1 : .bBitVec_64 .CNTPS_TVAL_EL1 ∈ direct := inGroup2 (by decide)
theorem named_CNTP_CTL_EL0 : .bBitVec_64 .CNTP_CTL_EL0 ∈ direct := inGroup2 (by decide)
theorem named_CNTP_CTL_S : .bBitVec_32 .CNTP_CTL_S ∈ direct := inGroup2 (by decide)
theorem named_CNTP_TVAL_EL0 : .bBitVec_64 .CNTP_TVAL_EL0 ∈ direct := inGroup2 (by decide)

private theorem inGroup3 {l : Loc} (h : l ∈ group3) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _
                                     (List.mem_append_left _
                                      (List.mem_append_left _
                                       (List.mem_append_left _
                                        (List.mem_append_left _
                                         (List.mem_append_left _
                                          (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))))))))))))))))
theorem named_CNTSR : .bBitVec_32 .CNTSR ∈ direct := inGroup3 (by decide)
theorem named_CNTVOFF_EL2 : .bBitVec_64 .CNTVOFF_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CNTV_CTL_EL0 : .bBitVec_64 .CNTV_CTL_EL0 ∈ direct := inGroup3 (by decide)
theorem named_CNTV_TVAL_EL0 : .bBitVec_64 .CNTV_TVAL_EL0 ∈ direct := inGroup3 (by decide)
theorem named_CONTEXTIDR_EL1 : .bBitVec_64 .CONTEXTIDR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_CONTEXTIDR_EL2 : .bBitVec_64 .CONTEXTIDR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CPACR_EL1 : .bBitVec_64 .CPACR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_CPTR_EL2 : .bBitVec_64 .CPTR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CPTR_EL3 : .bBitVec_64 .CPTR_EL3 ∈ direct := inGroup3 (by decide)
theorem named_CPTR_EL3_ESM_VALUE : .bInt .CPTR_EL3_ESM_VALUE ∈ direct := inGroup3 (by decide)
theorem named_CPTR_EL3_EZ_VALUE : .bInt .CPTR_EL3_EZ_VALUE ∈ direct := inGroup3 (by decide)
theorem named_CSSELR_EL1 : .bBitVec_64 .CSSELR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_CSSELR_S : .bBitVec_32 .CSSELR_S ∈ direct := inGroup3 (by decide)
theorem named_CTIAUTHSTATUS : .bBitVec_32 .CTIAUTHSTATUS ∈ direct := inGroup3 (by decide)
theorem named_CTICIDR0 : .bBitVec_32 .CTICIDR0 ∈ direct := inGroup3 (by decide)
theorem named_CTICIDR1 : .bBitVec_32 .CTICIDR1 ∈ direct := inGroup3 (by decide)
theorem named_CTICIDR2 : .bBitVec_32 .CTICIDR2 ∈ direct := inGroup3 (by decide)
theorem named_CTICIDR3 : .bBitVec_32 .CTICIDR3 ∈ direct := inGroup3 (by decide)
theorem named_CTICONTROL : .bBitVec_32 .CTICONTROL ∈ direct := inGroup3 (by decide)
theorem named_CTIDEVARCH : .bBitVec_32 .CTIDEVARCH ∈ direct := inGroup3 (by decide)
theorem named_CTIDEVCTL : .bBitVec_32 .CTIDEVCTL ∈ direct := inGroup3 (by decide)
theorem named_CTIDEVID : .bBitVec_32 .CTIDEVID ∈ direct := inGroup3 (by decide)
theorem named_CTIDEVID1 : .bBitVec_32 .CTIDEVID1 ∈ direct := inGroup3 (by decide)
theorem named_CTIDEVID2 : .bBitVec_32 .CTIDEVID2 ∈ direct := inGroup3 (by decide)

private theorem inGroup4 {l : Loc} (h : l ∈ group4) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _
                                     (List.mem_append_left _
                                      (List.mem_append_left _
                                       (List.mem_append_left _
                                        (List.mem_append_left _
                                         (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))))))))))))))
theorem named_CTIDEVTYPE : .bBitVec_32 .CTIDEVTYPE ∈ direct := inGroup4 (by decide)
theorem named_CTIITCTRL : .bBitVec_32 .CTIITCTRL ∈ direct := inGroup4 (by decide)
theorem named_CTILAR : .bBitVec_32 .CTILAR ∈ direct := inGroup4 (by decide)
theorem named_CTILSR : .bBitVec_32 .CTILSR ∈ direct := inGroup4 (by decide)
theorem named_CTIPIDR0 : .bBitVec_32 .CTIPIDR0 ∈ direct := inGroup4 (by decide)
theorem named_CTIPIDR1 : .bBitVec_32 .CTIPIDR1 ∈ direct := inGroup4 (by decide)
theorem named_CTIPIDR2 : .bBitVec_32 .CTIPIDR2 ∈ direct := inGroup4 (by decide)
theorem named_CTIPIDR3 : .bBitVec_32 .CTIPIDR3 ∈ direct := inGroup4 (by decide)
theorem named_CTIPIDR4 : .bBitVec_32 .CTIPIDR4 ∈ direct := inGroup4 (by decide)
theorem named_CTR_EL0 : .bBitVec_64 .CTR_EL0 ∈ direct := inGroup4 (by decide)
theorem named_DACR32_EL2 : .bBitVec_64 .DACR32_EL2 ∈ direct := inGroup4 (by decide)
theorem named_DBGAUTHSTATUS_EL1 : .bBitVec_64 .DBGAUTHSTATUS_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DBGBCR_EL1 : .bVector_BitVec_64_64 .DBGBCR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DBGBVR_EL1 : .bVector_BitVec_64_64 .DBGBVR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DBGCLAIMCLR_EL1 : .bBitVec_64 .DBGCLAIMCLR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DBGCLAIMSET_EL1 : .bBitVec_64 .DBGCLAIMSET_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DBGDEVID : .bBitVec_32 .DBGDEVID ∈ direct := inGroup4 (by decide)
theorem named_DBGDEVID1 : .bBitVec_32 .DBGDEVID1 ∈ direct := inGroup4 (by decide)
theorem named_DBGDEVID2 : .bBitVec_32 .DBGDEVID2 ∈ direct := inGroup4 (by decide)
theorem named_DBGDIDR : .bBitVec_32 .DBGDIDR ∈ direct := inGroup4 (by decide)
theorem named_DBGDSAR : .bBitVec_64 .DBGDSAR ∈ direct := inGroup4 (by decide)
theorem named_DBGDTRRX_EL0 : .bBitVec_64 .DBGDTRRX_EL0 ∈ direct := inGroup4 (by decide)
theorem named_DBGDTRTX_EL0 : .bBitVec_64 .DBGDTRTX_EL0 ∈ direct := inGroup4 (by decide)
theorem named_DBGPRCR_EL1 : .bBitVec_64 .DBGPRCR_EL1 ∈ direct := inGroup4 (by decide)

private theorem inGroup5 {l : Loc} (h : l ∈ group5) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _
                                     (List.mem_append_left _
                                      (List.mem_append_left _
                                       (List.mem_append_left _
                                        (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))))))))))))))
theorem named_DBGVCR32_EL2 : .bBitVec_64 .DBGVCR32_EL2 ∈ direct := inGroup5 (by decide)
theorem named_DBGWCR_EL1 : .bVector_BitVec_64_64 .DBGWCR_EL1 ∈ direct := inGroup5 (by decide)
theorem named_DBGWFAR : .bBitVec_32 .DBGWFAR ∈ direct := inGroup5 (by decide)
theorem named_DBGWVR_EL1 : .bVector_BitVec_64_64 .DBGWVR_EL1 ∈ direct := inGroup5 (by decide)
theorem named_DCZID_EL0 : .bBitVec_64 .DCZID_EL0 ∈ direct := inGroup5 (by decide)
theorem named_DFSR_S : .bBitVec_32 .DFSR_S ∈ direct := inGroup5 (by decide)
theorem named_DISR_EL1 : .bBitVec_64 .DISR_EL1 ∈ direct := inGroup5 (by decide)
theorem named_DLR_EL0 : .bBitVec_64 .DLR_EL0 ∈ direct := inGroup5 (by decide)
theorem named_DSPSR_EL0 : .bBitVec_64 .DSPSR_EL0 ∈ direct := inGroup5 (by decide)
theorem named_EDAA32PFR : .bBitVec_64 .EDAA32PFR ∈ direct := inGroup5 (by decide)
theorem named_EDCIDR0 : .bBitVec_32 .EDCIDR0 ∈ direct := inGroup5 (by decide)
theorem named_EDCIDR1 : .bBitVec_32 .EDCIDR1 ∈ direct := inGroup5 (by decide)
theorem named_EDCIDR2 : .bBitVec_32 .EDCIDR2 ∈ direct := inGroup5 (by decide)
theorem named_EDCIDR3 : .bBitVec_32 .EDCIDR3 ∈ direct := inGroup5 (by decide)
theorem named_EDDEVARCH : .bBitVec_32 .EDDEVARCH ∈ direct := inGroup5 (by decide)
theorem named_EDDEVID : .bBitVec_32 .EDDEVID ∈ direct := inGroup5 (by decide)
theorem named_EDDEVID1 : .bBitVec_32 .EDDEVID1 ∈ direct := inGroup5 (by decide)
theorem named_EDDEVID2 : .bBitVec_32 .EDDEVID2 ∈ direct := inGroup5 (by decide)
theorem named_EDDEVTYPE : .bBitVec_32 .EDDEVTYPE ∈ direct := inGroup5 (by decide)
theorem named_EDDFR : .bBitVec_64 .EDDFR ∈ direct := inGroup5 (by decide)
theorem named_EDDFR1 : .bBitVec_64 .EDDFR1 ∈ direct := inGroup5 (by decide)
theorem named_EDECR : .bBitVec_32 .EDECR ∈ direct := inGroup5 (by decide)
theorem named_EDESR : .bBitVec_32 .EDESR ∈ direct := inGroup5 (by decide)
theorem named_EDHSR : .bBitVec_64 .EDHSR ∈ direct := inGroup5 (by decide)

private theorem inGroup6 {l : Loc} (h : l ∈ group6) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _
                                     (List.mem_append_left _
                                      (List.mem_append_left _
                                       (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))))))))))))
theorem named_EDITCTRL : .bBitVec_32 .EDITCTRL ∈ direct := inGroup6 (by decide)
theorem named_EDLAR : .bBitVec_32 .EDLAR ∈ direct := inGroup6 (by decide)
theorem named_EDLSR : .bBitVec_32 .EDLSR ∈ direct := inGroup6 (by decide)
theorem named_EDPCSR : .bBitVec_64 .EDPCSR ∈ direct := inGroup6 (by decide)
theorem named_EDPFR : .bBitVec_64 .EDPFR ∈ direct := inGroup6 (by decide)
theorem named_EDPIDR0 : .bBitVec_32 .EDPIDR0 ∈ direct := inGroup6 (by decide)
theorem named_EDPIDR1 : .bBitVec_32 .EDPIDR1 ∈ direct := inGroup6 (by decide)
theorem named_EDPIDR2 : .bBitVec_32 .EDPIDR2 ∈ direct := inGroup6 (by decide)
theorem named_EDPIDR3 : .bBitVec_32 .EDPIDR3 ∈ direct := inGroup6 (by decide)
theorem named_EDPIDR4 : .bBitVec_32 .EDPIDR4 ∈ direct := inGroup6 (by decide)
theorem named_EDPRCR : .bBitVec_32 .EDPRCR ∈ direct := inGroup6 (by decide)
theorem named_EDPRSR : .bBitVec_32 .EDPRSR ∈ direct := inGroup6 (by decide)
theorem named_EDRCR : .bBitVec_32 .EDRCR ∈ direct := inGroup6 (by decide)
theorem named_EDVIDSR : .bBitVec_32 .EDVIDSR ∈ direct := inGroup6 (by decide)
theorem named_ELR_EL2 : .bBitVec_64 .ELR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_ERRIDR_EL1 : .bBitVec_64 .ERRIDR_EL1 ∈ direct := inGroup6 (by decide)
theorem named_ERRSELR_EL1 : .bBitVec_64 .ERRSELR_EL1 ∈ direct := inGroup6 (by decide)
theorem named_ERRnFR : .bVector_BitVec_64_4 .ERRnFR ∈ direct := inGroup6 (by decide)
theorem named_ESR_EL1 : .bBitVec_64 .ESR_EL1 ∈ direct := inGroup6 (by decide)
theorem named_ESR_EL2 : .bBitVec_64 .ESR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_ESR_EL3 : .bBitVec_64 .ESR_EL3 ∈ direct := inGroup6 (by decide)
theorem named_FCSEIDR : .bBitVec_32 .FCSEIDR ∈ direct := inGroup6 (by decide)
theorem named_FEAT_AA32BF16_IMPLEMENTED : .bBool .FEAT_AA32BF16_IMPLEMENTED ∈ direct :=
  inGroup6 (by decide)
theorem named_FEAT_AA32EL0_IMPLEMENTED : .bBool .FEAT_AA32EL0_IMPLEMENTED ∈ direct :=
  inGroup6 (by decide)

private theorem inGroup7 {l : Loc} (h : l ∈ group7) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _
                                     (List.mem_append_left _
                                      (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))))))))))))
theorem named_FEAT_AA32EL1_IMPLEMENTED : .bBool .FEAT_AA32EL1_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AA32EL2_IMPLEMENTED : .bBool .FEAT_AA32EL2_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AA32EL3_IMPLEMENTED : .bBool .FEAT_AA32EL3_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AA32HPD_IMPLEMENTED : .bBool .FEAT_AA32HPD_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AA32I8MM_IMPLEMENTED : .bBool .FEAT_AA32I8MM_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AA64EL0_IMPLEMENTED : .bBool .FEAT_AA64EL0_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AA64EL1_IMPLEMENTED : .bBool .FEAT_AA64EL1_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AA64EL2_IMPLEMENTED : .bBool .FEAT_AA64EL2_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AA64EL3_IMPLEMENTED : .bBool .FEAT_AA64EL3_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_ABLE_IMPLEMENTED : .bBool .FEAT_ABLE_IMPLEMENTED ∈ direct := inGroup7 (by decide)
theorem named_FEAT_ADERR_IMPLEMENTED : .bBool .FEAT_ADERR_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AES_IMPLEMENTED : .bBool .FEAT_AES_IMPLEMENTED ∈ direct := inGroup7 (by decide)
theorem named_FEAT_AFP_IMPLEMENTED : .bBool .FEAT_AFP_IMPLEMENTED ∈ direct := inGroup7 (by decide)
theorem named_FEAT_AIE_IMPLEMENTED : .bBool .FEAT_AIE_IMPLEMENTED ∈ direct := inGroup7 (by decide)
theorem named_FEAT_AMUv1_IMPLEMENTED : .bBool .FEAT_AMUv1_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AMUv1p1_IMPLEMENTED : .bBool .FEAT_AMUv1p1_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_ANERR_IMPLEMENTED : .bBool .FEAT_ANERR_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_ASMv8p2_IMPLEMENTED : .bBool .FEAT_ASMv8p2_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_AdvSIMD_IMPLEMENTED : .bBool .FEAT_AdvSIMD_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_BBM_IMPLEMENTED : .bBool .FEAT_BBM_IMPLEMENTED ∈ direct := inGroup7 (by decide)
theorem named_FEAT_BF16_IMPLEMENTED : .bBool .FEAT_BF16_IMPLEMENTED ∈ direct := inGroup7 (by decide)
theorem named_FEAT_BRBE_IMPLEMENTED : .bBool .FEAT_BRBE_IMPLEMENTED ∈ direct := inGroup7 (by decide)
theorem named_FEAT_BRBEv1p1_IMPLEMENTED : .bBool .FEAT_BRBEv1p1_IMPLEMENTED ∈ direct :=
  inGroup7 (by decide)
theorem named_FEAT_BTI_IMPLEMENTED : .bBool .FEAT_BTI_IMPLEMENTED ∈ direct := inGroup7 (by decide)

private theorem inGroup8 {l : Loc} (h : l ∈ group8) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _
                                     (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))))))))))
theorem named_FEAT_CCIDX_IMPLEMENTED : .bBool .FEAT_CCIDX_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_CHK_IMPLEMENTED : .bBool .FEAT_CHK_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_CLRBHB_IMPLEMENTED : .bBool .FEAT_CLRBHB_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_CMOW_IMPLEMENTED : .bBool .FEAT_CMOW_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_CNTSC_IMPLEMENTED : .bBool .FEAT_CNTSC_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_CONSTPACFIELD_IMPLEMENTED : .bBool .FEAT_CONSTPACFIELD_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_CRC32_IMPLEMENTED : .bBool .FEAT_CRC32_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_CSSC_IMPLEMENTED : .bBool .FEAT_CSSC_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_CSV2_1p1_IMPLEMENTED : .bBool .FEAT_CSV2_1p1_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_CSV2_1p2_IMPLEMENTED : .bBool .FEAT_CSV2_1p2_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_CSV2_2_IMPLEMENTED : .bBool .FEAT_CSV2_2_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_CSV2_3_IMPLEMENTED : .bBool .FEAT_CSV2_3_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_CSV2_IMPLEMENTED : .bBool .FEAT_CSV2_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_CSV3_IMPLEMENTED : .bBool .FEAT_CSV3_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_D128_IMPLEMENTED : .bBool .FEAT_D128_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_DGH_IMPLEMENTED : .bBool .FEAT_DGH_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_DIT_IMPLEMENTED : .bBool .FEAT_DIT_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_DPB2_IMPLEMENTED : .bBool .FEAT_DPB2_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_DPB_IMPLEMENTED : .bBool .FEAT_DPB_IMPLEMENTED ∈ direct := inGroup8 (by decide)
theorem named_FEAT_Debugv8p1_IMPLEMENTED : .bBool .FEAT_Debugv8p1_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_Debugv8p2_IMPLEMENTED : .bBool .FEAT_Debugv8p2_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_Debugv8p4_IMPLEMENTED : .bBool .FEAT_Debugv8p4_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_Debugv8p8_IMPLEMENTED : .bBool .FEAT_Debugv8p8_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)
theorem named_FEAT_Debugv8p9_IMPLEMENTED : .bBool .FEAT_Debugv8p9_IMPLEMENTED ∈ direct :=
  inGroup8 (by decide)

private theorem inGroup9 {l : Loc} (h : l ∈ group9) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _
                                    (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))))))))))
theorem named_FEAT_DoPD_IMPLEMENTED : .bBool .FEAT_DoPD_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_DotProd_IMPLEMENTED : .bBool .FEAT_DotProd_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_DoubleFault2_IMPLEMENTED : .bBool .FEAT_DoubleFault2_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_DoubleFault_IMPLEMENTED : .bBool .FEAT_DoubleFault_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_DoubleLock_IMPLEMENTED : .bBool .FEAT_DoubleLock_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_E0PD_IMPLEMENTED : .bBool .FEAT_E0PD_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_EBEP_IMPLEMENTED : .bBool .FEAT_EBEP_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_EBF16_IMPLEMENTED : .bBool .FEAT_EBF16_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_ECBHB_IMPLEMENTED : .bBool .FEAT_ECBHB_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_ECV_IMPLEMENTED : .bBool .FEAT_ECV_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_EDHSR_IMPLEMENTED : .bBool .FEAT_EDHSR_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_EL0_IMPLEMENTED : .bBool .FEAT_EL0_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_EL1_IMPLEMENTED : .bBool .FEAT_EL1_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_EL2_IMPLEMENTED : .bBool .FEAT_EL2_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_EL3_IMPLEMENTED : .bBool .FEAT_EL3_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_EPAC_IMPLEMENTED : .bBool .FEAT_EPAC_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_ETE_IMPLEMENTED : .bBool .FEAT_ETE_IMPLEMENTED ∈ direct := inGroup9 (by decide)
theorem named_FEAT_ETEv1p1_IMPLEMENTED : .bBool .FEAT_ETEv1p1_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_ETEv1p2_IMPLEMENTED : .bBool .FEAT_ETEv1p2_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_ETEv1p3_IMPLEMENTED : .bBool .FEAT_ETEv1p3_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_ETMv4_IMPLEMENTED : .bBool .FEAT_ETMv4_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_ETMv4p1_IMPLEMENTED : .bBool .FEAT_ETMv4p1_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_ETMv4p2_IMPLEMENTED : .bBool .FEAT_ETMv4p2_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)
theorem named_FEAT_ETMv4p3_IMPLEMENTED : .bBool .FEAT_ETMv4p3_IMPLEMENTED ∈ direct :=
  inGroup9 (by decide)

private theorem inGroup10 {l : Loc} (h : l ∈ group10) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _
                                   (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))))))))
theorem named_FEAT_ETMv4p4_IMPLEMENTED : .bBool .FEAT_ETMv4p4_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_ETMv4p5_IMPLEMENTED : .bBool .FEAT_ETMv4p5_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_ETMv4p6_IMPLEMENTED : .bBool .FEAT_ETMv4p6_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_ETS2_IMPLEMENTED : .bBool .FEAT_ETS2_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_EVT_IMPLEMENTED : .bBool .FEAT_EVT_IMPLEMENTED ∈ direct := inGroup10 (by decide)
theorem named_FEAT_ExS_IMPLEMENTED : .bBool .FEAT_ExS_IMPLEMENTED ∈ direct := inGroup10 (by decide)
theorem named_FEAT_F32MM_IMPLEMENTED : .bBool .FEAT_F32MM_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_F64MM_IMPLEMENTED : .bBool .FEAT_F64MM_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_FCMA_IMPLEMENTED : .bBool .FEAT_FCMA_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_FGT2_IMPLEMENTED : .bBool .FEAT_FGT2_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_FGT_IMPLEMENTED : .bBool .FEAT_FGT_IMPLEMENTED ∈ direct := inGroup10 (by decide)
theorem named_FEAT_FHM_IMPLEMENTED : .bBool .FEAT_FHM_IMPLEMENTED ∈ direct := inGroup10 (by decide)
theorem named_FEAT_FP16_IMPLEMENTED : .bBool .FEAT_FP16_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_FPACCOMBINE_IMPLEMENTED : .bBool .FEAT_FPACCOMBINE_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_FPAC_IMPLEMENTED : .bBool .FEAT_FPAC_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_FP_IMPLEMENTED : .bBool .FEAT_FP_IMPLEMENTED ∈ direct := inGroup10 (by decide)
theorem named_FEAT_FRINTTS_IMPLEMENTED : .bBool .FEAT_FRINTTS_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_FlagM2_IMPLEMENTED : .bBool .FEAT_FlagM2_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_FlagM_IMPLEMENTED : .bBool .FEAT_FlagM_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_GCS_IMPLEMENTED : .bBool .FEAT_GCS_IMPLEMENTED ∈ direct := inGroup10 (by decide)
theorem named_FEAT_GICv3_IMPLEMENTED : .bBool .FEAT_GICv3_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_GICv3_LEGACY_IMPLEMENTED : .bBool .FEAT_GICv3_LEGACY_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_GICv3_NMI_IMPLEMENTED : .bBool .FEAT_GICv3_NMI_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)
theorem named_FEAT_GICv3_TDIR_IMPLEMENTED : .bBool .FEAT_GICv3_TDIR_IMPLEMENTED ∈ direct :=
  inGroup10 (by decide)

private theorem inGroup11 {l : Loc} (h : l ∈ group11) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _
                                  (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))))))))
theorem named_FEAT_GICv3p1_IMPLEMENTED : .bBool .FEAT_GICv3p1_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_GICv4_IMPLEMENTED : .bBool .FEAT_GICv4_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_GICv4p1_IMPLEMENTED : .bBool .FEAT_GICv4p1_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_GTG_IMPLEMENTED : .bBool .FEAT_GTG_IMPLEMENTED ∈ direct := inGroup11 (by decide)
theorem named_FEAT_HAFDBS_IMPLEMENTED : .bBool .FEAT_HAFDBS_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_HAFT_IMPLEMENTED : .bBool .FEAT_HAFT_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_HBC_IMPLEMENTED : .bBool .FEAT_HBC_IMPLEMENTED ∈ direct := inGroup11 (by decide)
theorem named_FEAT_HCX_IMPLEMENTED : .bBool .FEAT_HCX_IMPLEMENTED ∈ direct := inGroup11 (by decide)
theorem named_FEAT_HPDS2_IMPLEMENTED : .bBool .FEAT_HPDS2_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_HPDS_IMPLEMENTED : .bBool .FEAT_HPDS_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_HPMN0_IMPLEMENTED : .bBool .FEAT_HPMN0_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_I8MM_IMPLEMENTED : .bBool .FEAT_I8MM_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_IDST_IMPLEMENTED : .bBool .FEAT_IDST_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_IESB_IMPLEMENTED : .bBool .FEAT_IESB_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_ITE_IMPLEMENTED : .bBool .FEAT_ITE_IMPLEMENTED ∈ direct := inGroup11 (by decide)
theorem named_FEAT_IVIPT_IMPLEMENTED : .bBool .FEAT_IVIPT_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_JSCVT_IMPLEMENTED : .bBool .FEAT_JSCVT_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_LOR_IMPLEMENTED : .bBool .FEAT_LOR_IMPLEMENTED ∈ direct := inGroup11 (by decide)
theorem named_FEAT_LPA2_IMPLEMENTED : .bBool .FEAT_LPA2_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_LPA_IMPLEMENTED : .bBool .FEAT_LPA_IMPLEMENTED ∈ direct := inGroup11 (by decide)
theorem named_FEAT_LRCPC2_IMPLEMENTED : .bBool .FEAT_LRCPC2_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_LRCPC3_IMPLEMENTED : .bBool .FEAT_LRCPC3_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_LRCPC_IMPLEMENTED : .bBool .FEAT_LRCPC_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)
theorem named_FEAT_LS64_ACCDATA_IMPLEMENTED : .bBool .FEAT_LS64_ACCDATA_IMPLEMENTED ∈ direct :=
  inGroup11 (by decide)

private theorem inGroup12 {l : Loc} (h : l ∈ group12) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _
                                 (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))))))
theorem named_FEAT_LS64_IMPLEMENTED : .bBool .FEAT_LS64_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_LS64_V_IMPLEMENTED : .bBool .FEAT_LS64_V_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_LSE128_IMPLEMENTED : .bBool .FEAT_LSE128_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_LSE2_IMPLEMENTED : .bBool .FEAT_LSE2_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_LSE_IMPLEMENTED : .bBool .FEAT_LSE_IMPLEMENTED ∈ direct := inGroup12 (by decide)
theorem named_FEAT_LSMAOC_IMPLEMENTED : .bBool .FEAT_LSMAOC_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_LVA3_IMPLEMENTED : .bBool .FEAT_LVA3_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_LVA_IMPLEMENTED : .bBool .FEAT_LVA_IMPLEMENTED ∈ direct := inGroup12 (by decide)
theorem named_FEAT_MEC_IMPLEMENTED : .bBool .FEAT_MEC_IMPLEMENTED ∈ direct := inGroup12 (by decide)
theorem named_FEAT_MOPS_IMPLEMENTED : .bBool .FEAT_MOPS_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MPAM_IMPLEMENTED : .bBool .FEAT_MPAM_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MPAMv0p1_IMPLEMENTED : .bBool .FEAT_MPAMv0p1_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MPAMv1p1_IMPLEMENTED : .bBool .FEAT_MPAMv1p1_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE2_IMPLEMENTED : .bBool .FEAT_MTE2_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE3_IMPLEMENTED : .bBool .FEAT_MTE3_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE4_IMPLEMENTED : .bBool .FEAT_MTE4_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE_ASYM_FAULT_IMPLEMENTED : .bBool .FEAT_MTE_ASYM_FAULT_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE_ASYNC_IMPLEMENTED : .bBool .FEAT_MTE_ASYNC_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED : .bBool .FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED ∈
    direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE_IMPLEMENTED : .bBool .FEAT_MTE_IMPLEMENTED ∈ direct := inGroup12 (by decide)
theorem named_FEAT_MTE_NO_ADDRESS_TAGS_IMPLEMENTED : .bBool .FEAT_MTE_NO_ADDRESS_TAGS_IMPLEMENTED ∈
    direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE_PERM_IMPLEMENTED : .bBool .FEAT_MTE_PERM_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE_STORE_ONLY_IMPLEMENTED : .bBool .FEAT_MTE_STORE_ONLY_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)
theorem named_FEAT_MTE_TAGGED_FAR_IMPLEMENTED : .bBool .FEAT_MTE_TAGGED_FAR_IMPLEMENTED ∈ direct :=
  inGroup12 (by decide)

private theorem inGroup13 {l : Loc} (h : l ∈ group13) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _
                                (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))))))
theorem named_FEAT_MTPMU_IMPLEMENTED : .bBool .FEAT_MTPMU_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_NMI_IMPLEMENTED : .bBool .FEAT_NMI_IMPLEMENTED ∈ direct := inGroup13 (by decide)
theorem named_FEAT_NV2_IMPLEMENTED : .bBool .FEAT_NV2_IMPLEMENTED ∈ direct := inGroup13 (by decide)
theorem named_FEAT_NV_IMPLEMENTED : .bBool .FEAT_NV_IMPLEMENTED ∈ direct := inGroup13 (by decide)
theorem named_FEAT_PACIMP_IMPLEMENTED : .bBool .FEAT_PACIMP_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PACQARMA3_IMPLEMENTED : .bBool .FEAT_PACQARMA3_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PACQARMA5_IMPLEMENTED : .bBool .FEAT_PACQARMA5_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PAN2_IMPLEMENTED : .bBool .FEAT_PAN2_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PAN3_IMPLEMENTED : .bBool .FEAT_PAN3_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PAN_IMPLEMENTED : .bBool .FEAT_PAN_IMPLEMENTED ∈ direct := inGroup13 (by decide)
theorem named_FEAT_PAuth2_IMPLEMENTED : .bBool .FEAT_PAuth2_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PAuth_IMPLEMENTED : .bBool .FEAT_PAuth_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PCSRv8_IMPLEMENTED : .bBool .FEAT_PCSRv8_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PCSRv8p2_IMPLEMENTED : .bBool .FEAT_PCSRv8p2_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PCSRv8p9_IMPLEMENTED : .bBool .FEAT_PCSRv8p9_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PFAR_IMPLEMENTED : .bBool .FEAT_PFAR_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PMULL_IMPLEMENTED : .bBool .FEAT_PMULL_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PMUv3_EDGE_IMPLEMENTED : .bBool .FEAT_PMUv3_EDGE_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PMUv3_EXT32_IMPLEMENTED : .bBool .FEAT_PMUv3_EXT32_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PMUv3_EXT64_IMPLEMENTED : .bBool .FEAT_PMUv3_EXT64_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PMUv3_EXT_IMPLEMENTED : .bBool .FEAT_PMUv3_EXT_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PMUv3_ICNTR_IMPLEMENTED : .bBool .FEAT_PMUv3_ICNTR_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PMUv3_IMPLEMENTED : .bBool .FEAT_PMUv3_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)
theorem named_FEAT_PMUv3_SS_IMPLEMENTED : .bBool .FEAT_PMUv3_SS_IMPLEMENTED ∈ direct :=
  inGroup13 (by decide)

private theorem inGroup14 {l : Loc} (h : l ∈ group14) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _
                               (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))))
theorem named_FEAT_PMUv3_TH_IMPLEMENTED : .bBool .FEAT_PMUv3_TH_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_PMUv3p1_IMPLEMENTED : .bBool .FEAT_PMUv3p1_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_PMUv3p4_IMPLEMENTED : .bBool .FEAT_PMUv3p4_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_PMUv3p5_IMPLEMENTED : .bBool .FEAT_PMUv3p5_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_PMUv3p7_IMPLEMENTED : .bBool .FEAT_PMUv3p7_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_PMUv3p8_IMPLEMENTED : .bBool .FEAT_PMUv3p8_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_PMUv3p9_IMPLEMENTED : .bBool .FEAT_PMUv3p9_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_PRFMSLC_IMPLEMENTED : .bBool .FEAT_PRFMSLC_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_RASSAv1p1_IMPLEMENTED : .bBool .FEAT_RASSAv1p1_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_RASSAv2_IMPLEMENTED : .bBool .FEAT_RASSAv2_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_RAS_IMPLEMENTED : .bBool .FEAT_RAS_IMPLEMENTED ∈ direct := inGroup14 (by decide)
theorem named_FEAT_RASv1p1_IMPLEMENTED : .bBool .FEAT_RASv1p1_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_RASv2_IMPLEMENTED : .bBool .FEAT_RASv2_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_RDM_IMPLEMENTED : .bBool .FEAT_RDM_IMPLEMENTED ∈ direct := inGroup14 (by decide)
theorem named_FEAT_RME_IMPLEMENTED : .bBool .FEAT_RME_IMPLEMENTED ∈ direct := inGroup14 (by decide)
theorem named_FEAT_RNG_IMPLEMENTED : .bBool .FEAT_RNG_IMPLEMENTED ∈ direct := inGroup14 (by decide)
theorem named_FEAT_RNG_TRAP_IMPLEMENTED : .bBool .FEAT_RNG_TRAP_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_RPRES_IMPLEMENTED : .bBool .FEAT_RPRES_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_RPRFM_IMPLEMENTED : .bBool .FEAT_RPRFM_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_S1PIE_IMPLEMENTED : .bBool .FEAT_S1PIE_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_S1POE_IMPLEMENTED : .bBool .FEAT_S1POE_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_S2FWB_IMPLEMENTED : .bBool .FEAT_S2FWB_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_S2PIE_IMPLEMENTED : .bBool .FEAT_S2PIE_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)
theorem named_FEAT_S2POE_IMPLEMENTED : .bBool .FEAT_S2POE_IMPLEMENTED ∈ direct :=
  inGroup14 (by decide)

private theorem inGroup15 {l : Loc} (h : l ∈ group15) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _
                              (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))))
theorem named_FEAT_SB_IMPLEMENTED : .bBool .FEAT_SB_IMPLEMENTED ∈ direct := inGroup15 (by decide)
theorem named_FEAT_SCTLR2_IMPLEMENTED : .bBool .FEAT_SCTLR2_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SEBEP_IMPLEMENTED : .bBool .FEAT_SEBEP_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SEL2_IMPLEMENTED : .bBool .FEAT_SEL2_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SHA1_IMPLEMENTED : .bBool .FEAT_SHA1_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SHA256_IMPLEMENTED : .bBool .FEAT_SHA256_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SHA3_IMPLEMENTED : .bBool .FEAT_SHA3_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SHA512_IMPLEMENTED : .bBool .FEAT_SHA512_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SM3_IMPLEMENTED : .bBool .FEAT_SM3_IMPLEMENTED ∈ direct := inGroup15 (by decide)
theorem named_FEAT_SM4_IMPLEMENTED : .bBool .FEAT_SM4_IMPLEMENTED ∈ direct := inGroup15 (by decide)
theorem named_FEAT_SME2_IMPLEMENTED : .bBool .FEAT_SME2_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SME2p1_IMPLEMENTED : .bBool .FEAT_SME2p1_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SME_F16F16_IMPLEMENTED : .bBool .FEAT_SME_F16F16_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SME_F64F64_IMPLEMENTED : .bBool .FEAT_SME_F64F64_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SME_FA64_IMPLEMENTED : .bBool .FEAT_SME_FA64_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SME_I16I64_IMPLEMENTED : .bBool .FEAT_SME_I16I64_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SME_IMPLEMENTED : .bBool .FEAT_SME_IMPLEMENTED ∈ direct := inGroup15 (by decide)
theorem named_FEAT_SPECRES2_IMPLEMENTED : .bBool .FEAT_SPECRES2_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SPECRES_IMPLEMENTED : .bBool .FEAT_SPECRES_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SPE_CRR_IMPLEMENTED : .bBool .FEAT_SPE_CRR_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SPE_FDS_IMPLEMENTED : .bBool .FEAT_SPE_FDS_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SPE_IMPLEMENTED : .bBool .FEAT_SPE_IMPLEMENTED ∈ direct := inGroup15 (by decide)
theorem named_FEAT_SPEv1p1_IMPLEMENTED : .bBool .FEAT_SPEv1p1_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)
theorem named_FEAT_SPEv1p2_IMPLEMENTED : .bBool .FEAT_SPEv1p2_IMPLEMENTED ∈ direct :=
  inGroup15 (by decide)

private theorem inGroup16 {l : Loc} (h : l ∈ group16) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _
                             (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))
theorem named_FEAT_SPEv1p3_IMPLEMENTED : .bBool .FEAT_SPEv1p3_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SPEv1p4_IMPLEMENTED : .bBool .FEAT_SPEv1p4_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SPMU_IMPLEMENTED : .bBool .FEAT_SPMU_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SSBS2_IMPLEMENTED : .bBool .FEAT_SSBS2_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SSBS_IMPLEMENTED : .bBool .FEAT_SSBS_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SVE2_IMPLEMENTED : .bBool .FEAT_SVE2_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SVE2p1_IMPLEMENTED : .bBool .FEAT_SVE2p1_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SVE_AES_IMPLEMENTED : .bBool .FEAT_SVE_AES_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SVE_B16B16_IMPLEMENTED : .bBool .FEAT_SVE_B16B16_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SVE_BitPerm_IMPLEMENTED : .bBool .FEAT_SVE_BitPerm_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SVE_IMPLEMENTED : .bBool .FEAT_SVE_IMPLEMENTED ∈ direct := inGroup16 (by decide)
theorem named_FEAT_SVE_PMULL128_IMPLEMENTED : .bBool .FEAT_SVE_PMULL128_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SVE_SHA3_IMPLEMENTED : .bBool .FEAT_SVE_SHA3_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SVE_SM4_IMPLEMENTED : .bBool .FEAT_SVE_SM4_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SYSINSTR128_IMPLEMENTED : .bBool .FEAT_SYSINSTR128_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_SYSREG128_IMPLEMENTED : .bBool .FEAT_SYSREG128_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_TCR2_IMPLEMENTED : .bBool .FEAT_TCR2_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_THE_IMPLEMENTED : .bBool .FEAT_THE_IMPLEMENTED ∈ direct := inGroup16 (by decide)
theorem named_FEAT_TIDCP1_IMPLEMENTED : .bBool .FEAT_TIDCP1_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_TLBIOS_IMPLEMENTED : .bBool .FEAT_TLBIOS_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_TLBIRANGE_IMPLEMENTED : .bBool .FEAT_TLBIRANGE_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_TME_IMPLEMENTED : .bBool .FEAT_TME_IMPLEMENTED ∈ direct := inGroup16 (by decide)
theorem named_FEAT_TRBE_EXT_IMPLEMENTED : .bBool .FEAT_TRBE_EXT_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)
theorem named_FEAT_TRBE_IMPLEMENTED : .bBool .FEAT_TRBE_IMPLEMENTED ∈ direct :=
  inGroup16 (by decide)

private theorem inGroup17 {l : Loc} (h : l ∈ group17) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _
                            (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))
theorem named_FEAT_TRBE_MPAM_IMPLEMENTED : .bBool .FEAT_TRBE_MPAM_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FEAT_TRC_EXT_IMPLEMENTED : .bBool .FEAT_TRC_EXT_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FEAT_TRC_SR_IMPLEMENTED : .bBool .FEAT_TRC_SR_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FEAT_TRF_IMPLEMENTED : .bBool .FEAT_TRF_IMPLEMENTED ∈ direct := inGroup17 (by decide)
theorem named_FEAT_TTCNP_IMPLEMENTED : .bBool .FEAT_TTCNP_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FEAT_TTL_IMPLEMENTED : .bBool .FEAT_TTL_IMPLEMENTED ∈ direct := inGroup17 (by decide)
theorem named_FEAT_TTST_IMPLEMENTED : .bBool .FEAT_TTST_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FEAT_TWED_IMPLEMENTED : .bBool .FEAT_TWED_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FEAT_UAO_IMPLEMENTED : .bBool .FEAT_UAO_IMPLEMENTED ∈ direct := inGroup17 (by decide)
theorem named_FEAT_VHE_IMPLEMENTED : .bBool .FEAT_VHE_IMPLEMENTED ∈ direct := inGroup17 (by decide)
theorem named_FEAT_VMID16_IMPLEMENTED : .bBool .FEAT_VMID16_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FEAT_VPIPT_IMPLEMENTED : .bBool .FEAT_VPIPT_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FEAT_WFxT_IMPLEMENTED : .bBool .FEAT_WFxT_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FEAT_XNX_IMPLEMENTED : .bBool .FEAT_XNX_IMPLEMENTED ∈ direct := inGroup17 (by decide)
theorem named_FEAT_XS_IMPLEMENTED : .bBool .FEAT_XS_IMPLEMENTED ∈ direct := inGroup17 (by decide)
theorem named_FEAT_nTLBPA_IMPLEMENTED : .bBool .FEAT_nTLBPA_IMPLEMENTED ∈ direct :=
  inGroup17 (by decide)
theorem named_FPCR : .field .FPCR ∈ direct := inGroup17 (by decide)
theorem named_FPEXC32_EL2 : .bBitVec_64 .FPEXC32_EL2 ∈ direct := inGroup17 (by decide)
theorem named_FPSID : .bBitVec_32 .FPSID ∈ direct := inGroup17 (by decide)
theorem named_FPSR : .field .FPSR ∈ direct := inGroup17 (by decide)
theorem named_FeatureImpl : .field .FeatureImpl ∈ direct := inGroup17 (by decide)
theorem named_GCR_EL1 : .bBitVec_64 .GCR_EL1 ∈ direct := inGroup17 (by decide)
theorem named_GCSCRE0_EL1 : .bBitVec_64 .GCSCRE0_EL1 ∈ direct := inGroup17 (by decide)
theorem named_GCSCR_EL1 : .bBitVec_64 .GCSCR_EL1 ∈ direct := inGroup17 (by decide)

private theorem inGroup18 {l : Loc} (h : l ∈ group18) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _
                           (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))
theorem named_GCSCR_EL2 : .bBitVec_64 .GCSCR_EL2 ∈ direct := inGroup18 (by decide)
theorem named_GCSCR_EL3 : .bBitVec_64 .GCSCR_EL3 ∈ direct := inGroup18 (by decide)
theorem named_GCSPR_EL0 : .bBitVec_64 .GCSPR_EL0 ∈ direct := inGroup18 (by decide)
theorem named_GCSPR_EL1 : .bBitVec_64 .GCSPR_EL1 ∈ direct := inGroup18 (by decide)
theorem named_GCSPR_EL2 : .bBitVec_64 .GCSPR_EL2 ∈ direct := inGroup18 (by decide)
theorem named_GCSPR_EL3 : .bBitVec_64 .GCSPR_EL3 ∈ direct := inGroup18 (by decide)
theorem named_GICC_ABPR : .bBitVec_32 .GICC_ABPR ∈ direct := inGroup18 (by decide)
theorem named_GICC_AEOIR : .bBitVec_32 .GICC_AEOIR ∈ direct := inGroup18 (by decide)
theorem named_GICC_AHPPIR : .bBitVec_32 .GICC_AHPPIR ∈ direct := inGroup18 (by decide)
theorem named_GICC_AIAR : .bBitVec_32 .GICC_AIAR ∈ direct := inGroup18 (by decide)
theorem named_GICC_BPR : .bBitVec_32 .GICC_BPR ∈ direct := inGroup18 (by decide)
theorem named_GICC_CTLR : .bBitVec_32 .GICC_CTLR ∈ direct := inGroup18 (by decide)
theorem named_GICC_DIR : .bBitVec_32 .GICC_DIR ∈ direct := inGroup18 (by decide)
theorem named_GICC_EOIR : .bBitVec_32 .GICC_EOIR ∈ direct := inGroup18 (by decide)
theorem named_GICC_HPPIR : .bBitVec_32 .GICC_HPPIR ∈ direct := inGroup18 (by decide)
theorem named_GICC_IAR : .bBitVec_32 .GICC_IAR ∈ direct := inGroup18 (by decide)
theorem named_GICC_PMR : .bBitVec_32 .GICC_PMR ∈ direct := inGroup18 (by decide)
theorem named_GICC_RPR : .bBitVec_32 .GICC_RPR ∈ direct := inGroup18 (by decide)
theorem named_GICC_STATUSR : .bBitVec_32 .GICC_STATUSR ∈ direct := inGroup18 (by decide)
theorem named_GICD_CLRSPI_NSR : .bBitVec_32 .GICD_CLRSPI_NSR ∈ direct := inGroup18 (by decide)
theorem named_GICD_CLRSPI_SR : .bBitVec_32 .GICD_CLRSPI_SR ∈ direct := inGroup18 (by decide)
theorem named_GICD_CTLR : .bBitVec_32 .GICD_CTLR ∈ direct := inGroup18 (by decide)
theorem named_GICD_IIDR : .bBitVec_32 .GICD_IIDR ∈ direct := inGroup18 (by decide)
theorem named_GICD_SETSPI_NSR : .bBitVec_32 .GICD_SETSPI_NSR ∈ direct := inGroup18 (by decide)

private theorem inGroup19 {l : Loc} (h : l ∈ group19) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _
                          (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))
theorem named_GICD_SETSPI_SR : .bBitVec_32 .GICD_SETSPI_SR ∈ direct := inGroup19 (by decide)
theorem named_GICD_SGIR : .bBitVec_32 .GICD_SGIR ∈ direct := inGroup19 (by decide)
theorem named_GICD_STATUSR : .bBitVec_32 .GICD_STATUSR ∈ direct := inGroup19 (by decide)
theorem named_GICD_TYPER : .bBitVec_32 .GICD_TYPER ∈ direct := inGroup19 (by decide)
theorem named_GICD_TYPER2 : .bBitVec_32 .GICD_TYPER2 ∈ direct := inGroup19 (by decide)
theorem named_GICH_EISR : .bBitVec_32 .GICH_EISR ∈ direct := inGroup19 (by decide)
theorem named_GICH_ELRSR : .bBitVec_32 .GICH_ELRSR ∈ direct := inGroup19 (by decide)
theorem named_GICH_HCR : .bBitVec_32 .GICH_HCR ∈ direct := inGroup19 (by decide)
theorem named_GICH_MISR : .bBitVec_32 .GICH_MISR ∈ direct := inGroup19 (by decide)
theorem named_GICH_VMCR : .bBitVec_32 .GICH_VMCR ∈ direct := inGroup19 (by decide)
theorem named_GICH_VTR : .bBitVec_32 .GICH_VTR ∈ direct := inGroup19 (by decide)
theorem named_GICM_CLRSPI_NSR : .bBitVec_32 .GICM_CLRSPI_NSR ∈ direct := inGroup19 (by decide)
theorem named_GICM_CLRSPI_SR : .bBitVec_32 .GICM_CLRSPI_SR ∈ direct := inGroup19 (by decide)
theorem named_GICM_IIDR : .bBitVec_32 .GICM_IIDR ∈ direct := inGroup19 (by decide)
theorem named_GICM_SETSPI_NSR : .bBitVec_32 .GICM_SETSPI_NSR ∈ direct := inGroup19 (by decide)
theorem named_GICM_SETSPI_SR : .bBitVec_32 .GICM_SETSPI_SR ∈ direct := inGroup19 (by decide)
theorem named_GICM_TYPER : .bBitVec_32 .GICM_TYPER ∈ direct := inGroup19 (by decide)
theorem named_GICR_CLRLPIR : .bBitVec_64 .GICR_CLRLPIR ∈ direct := inGroup19 (by decide)
theorem named_GICR_CTLR : .bBitVec_32 .GICR_CTLR ∈ direct := inGroup19 (by decide)
theorem named_GICR_IIDR : .bBitVec_32 .GICR_IIDR ∈ direct := inGroup19 (by decide)
theorem named_GICR_INMIR0 : .bBitVec_32 .GICR_INMIR0 ∈ direct := inGroup19 (by decide)
theorem named_GICR_INVALLR : .bBitVec_64 .GICR_INVALLR ∈ direct := inGroup19 (by decide)
theorem named_GICR_INVLPIR : .bBitVec_64 .GICR_INVLPIR ∈ direct := inGroup19 (by decide)
theorem named_GICR_ISENABLER0 : .bBitVec_32 .GICR_ISENABLER0 ∈ direct := inGroup19 (by decide)

private theorem inGroup20 {l : Loc} (h : l ∈ group20) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _
                        (List.mem_append_left _
                         (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))
theorem named_GICR_MPAMIDR : .bBitVec_32 .GICR_MPAMIDR ∈ direct := inGroup20 (by decide)
theorem named_GICR_PARTIDR : .bBitVec_32 .GICR_PARTIDR ∈ direct := inGroup20 (by decide)
theorem named_GICR_PENDBASER : .bBitVec_64 .GICR_PENDBASER ∈ direct := inGroup20 (by decide)
theorem named_GICR_PROPBASER : .bBitVec_64 .GICR_PROPBASER ∈ direct := inGroup20 (by decide)
theorem named_GICR_SETLPIR : .bBitVec_64 .GICR_SETLPIR ∈ direct := inGroup20 (by decide)
theorem named_GICR_STATUSR : .bBitVec_32 .GICR_STATUSR ∈ direct := inGroup20 (by decide)
theorem named_GICR_SYNCR : .bBitVec_32 .GICR_SYNCR ∈ direct := inGroup20 (by decide)
theorem named_GICR_VPENDBASER : .bBitVec_64 .GICR_VPENDBASER ∈ direct := inGroup20 (by decide)
theorem named_GICR_VPROPBASER : .bBitVec_64 .GICR_VPROPBASER ∈ direct := inGroup20 (by decide)
theorem named_GICR_VSGIPENDR : .bBitVec_32 .GICR_VSGIPENDR ∈ direct := inGroup20 (by decide)
theorem named_GICR_VSGIR : .bBitVec_32 .GICR_VSGIR ∈ direct := inGroup20 (by decide)
theorem named_GICR_WAKER : .bBitVec_32 .GICR_WAKER ∈ direct := inGroup20 (by decide)
theorem named_GICV_ABPR : .bBitVec_32 .GICV_ABPR ∈ direct := inGroup20 (by decide)
theorem named_GICV_AEOIR : .bBitVec_32 .GICV_AEOIR ∈ direct := inGroup20 (by decide)
theorem named_GICV_AHPPIR : .bBitVec_32 .GICV_AHPPIR ∈ direct := inGroup20 (by decide)
theorem named_GICV_AIAR : .bBitVec_32 .GICV_AIAR ∈ direct := inGroup20 (by decide)
theorem named_GICV_BPR : .bBitVec_32 .GICV_BPR ∈ direct := inGroup20 (by decide)
theorem named_GICV_CTLR : .bBitVec_32 .GICV_CTLR ∈ direct := inGroup20 (by decide)
theorem named_GICV_DIR : .bBitVec_32 .GICV_DIR ∈ direct := inGroup20 (by decide)
theorem named_GICV_EOIR : .bBitVec_32 .GICV_EOIR ∈ direct := inGroup20 (by decide)
theorem named_GICV_HPPIR : .bBitVec_32 .GICV_HPPIR ∈ direct := inGroup20 (by decide)
theorem named_GICV_IAR : .bBitVec_32 .GICV_IAR ∈ direct := inGroup20 (by decide)
theorem named_GICV_PMR : .bBitVec_32 .GICV_PMR ∈ direct := inGroup20 (by decide)
theorem named_GICV_RPR : .bBitVec_32 .GICV_RPR ∈ direct := inGroup20 (by decide)

private theorem inGroup21 {l : Loc} (h : l ∈ group21) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _
                       (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))
theorem named_GICV_STATUSR : .bBitVec_32 .GICV_STATUSR ∈ direct := inGroup21 (by decide)
theorem named_GITS_CBASER : .bBitVec_64 .GITS_CBASER ∈ direct := inGroup21 (by decide)
theorem named_GITS_CREADR : .bBitVec_64 .GITS_CREADR ∈ direct := inGroup21 (by decide)
theorem named_GITS_CTLR : .bBitVec_32 .GITS_CTLR ∈ direct := inGroup21 (by decide)
theorem named_GITS_CWRITER : .bBitVec_64 .GITS_CWRITER ∈ direct := inGroup21 (by decide)
theorem named_GITS_IIDR : .bBitVec_32 .GITS_IIDR ∈ direct := inGroup21 (by decide)
theorem named_GITS_MPAMIDR : .bBitVec_32 .GITS_MPAMIDR ∈ direct := inGroup21 (by decide)
theorem named_GITS_MPIDR : .bBitVec_32 .GITS_MPIDR ∈ direct := inGroup21 (by decide)
theorem named_GITS_PARTIDR : .bBitVec_32 .GITS_PARTIDR ∈ direct := inGroup21 (by decide)
theorem named_GITS_SGIR : .bBitVec_64 .GITS_SGIR ∈ direct := inGroup21 (by decide)
theorem named_GITS_STATUSR : .bBitVec_32 .GITS_STATUSR ∈ direct := inGroup21 (by decide)
theorem named_GITS_TYPER : .bBitVec_64 .GITS_TYPER ∈ direct := inGroup21 (by decide)
theorem named_GMID_EL1 : .bBitVec_64 .GMID_EL1 ∈ direct := inGroup21 (by decide)
theorem named_GPCCR_EL3 : .bBitVec_64 .GPCCR_EL3 ∈ direct := inGroup21 (by decide)
theorem named_GPTBR_EL3 : .bBitVec_64 .GPTBR_EL3 ∈ direct := inGroup21 (by decide)
theorem named_HAFGRTR_EL2 : .bBitVec_64 .HAFGRTR_EL2 ∈ direct := inGroup21 (by decide)
theorem named_HCRX_EL2 : .bBitVec_64 .HCRX_EL2 ∈ direct := inGroup21 (by decide)
theorem named_HCR_EL2 : .bBitVec_64 .HCR_EL2 ∈ direct := inGroup21 (by decide)
theorem named_HDFGRTR2_EL2 : .bBitVec_64 .HDFGRTR2_EL2 ∈ direct := inGroup21 (by decide)
theorem named_HDFGRTR_EL2 : .bBitVec_64 .HDFGRTR_EL2 ∈ direct := inGroup21 (by decide)
theorem named_HDFGWTR2_EL2 : .bBitVec_64 .HDFGWTR2_EL2 ∈ direct := inGroup21 (by decide)
theorem named_HDFGWTR_EL2 : .bBitVec_64 .HDFGWTR_EL2 ∈ direct := inGroup21 (by decide)
theorem named_HFGITR2_EL2 : .bBitVec_64 .HFGITR2_EL2 ∈ direct := inGroup21 (by decide)
theorem named_HFGITR_EL2 : .bBitVec_64 .HFGITR_EL2 ∈ direct := inGroup21 (by decide)

private theorem inGroup22 {l : Loc} (h : l ∈ group22) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))
theorem named_HFGRTR2_EL2 : .bBitVec_64 .HFGRTR2_EL2 ∈ direct := inGroup22 (by decide)
theorem named_HFGRTR_EL2 : .bBitVec_64 .HFGRTR_EL2 ∈ direct := inGroup22 (by decide)
theorem named_HFGWTR2_EL2 : .bBitVec_64 .HFGWTR2_EL2 ∈ direct := inGroup22 (by decide)
theorem named_HFGWTR_EL2 : .bBitVec_64 .HFGWTR_EL2 ∈ direct := inGroup22 (by decide)
theorem named_HPFAR_EL2 : .bBitVec_64 .HPFAR_EL2 ∈ direct := inGroup22 (by decide)
theorem named_HSTR_EL2 : .bBitVec_64 .HSTR_EL2 ∈ direct := inGroup22 (by decide)
theorem named_HTTBR : .bBitVec_64 .HTTBR ∈ direct := inGroup22 (by decide)
theorem named_ICC_AP0R_EL1 : .bVector_BitVec_64_4 .ICC_AP0R_EL1 ∈ direct := inGroup22 (by decide)
theorem named_ICC_AP1R_EL1_NS : .bVector_BitVec_64_4 .ICC_AP1R_EL1_NS ∈ direct :=
  inGroup22 (by decide)
theorem named_ICC_AP1R_EL1_S : .bVector_BitVec_64_4 .ICC_AP1R_EL1_S ∈ direct :=
  inGroup22 (by decide)
theorem named_ICC_ASGI1R_EL1 : .bBitVec_64 .ICC_ASGI1R_EL1 ∈ direct := inGroup22 (by decide)
theorem named_ICC_BPR0_EL1 : .bBitVec_64 .ICC_BPR0_EL1 ∈ direct := inGroup22 (by decide)
theorem named_ICC_BPR1_EL1_NS : .bBitVec_64 .ICC_BPR1_EL1_NS ∈ direct := inGroup22 (by decide)
theorem named_ICC_BPR1_EL1_S : .bBitVec_64 .ICC_BPR1_EL1_S ∈ direct := inGroup22 (by decide)
theorem named_ICC_CTLR_EL1_NS : .bBitVec_64 .ICC_CTLR_EL1_NS ∈ direct := inGroup22 (by decide)
theorem named_ICC_CTLR_EL1_S : .bBitVec_64 .ICC_CTLR_EL1_S ∈ direct := inGroup22 (by decide)
theorem named_ICC_CTLR_EL3 : .bBitVec_64 .ICC_CTLR_EL3 ∈ direct := inGroup22 (by decide)
theorem named_ICC_DIR_EL1 : .bBitVec_64 .ICC_DIR_EL1 ∈ direct := inGroup22 (by decide)
theorem named_ICC_EOIR0_EL1 : .bBitVec_64 .ICC_EOIR0_EL1 ∈ direct := inGroup22 (by decide)
theorem named_ICC_EOIR1_EL1 : .bBitVec_64 .ICC_EOIR1_EL1 ∈ direct := inGroup22 (by decide)
theorem named_ICC_HPPIR0_EL1 : .bBitVec_64 .ICC_HPPIR0_EL1 ∈ direct := inGroup22 (by decide)
theorem named_ICC_HPPIR1_EL1 : .bBitVec_64 .ICC_HPPIR1_EL1 ∈ direct := inGroup22 (by decide)
theorem named_ICC_IAR0_EL1 : .bBitVec_64 .ICC_IAR0_EL1 ∈ direct := inGroup22 (by decide)
theorem named_ICC_IAR1_EL1 : .bBitVec_64 .ICC_IAR1_EL1 ∈ direct := inGroup22 (by decide)

private theorem inGroup23 {l : Loc} (h : l ∈ group23) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _
                     (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))
theorem named_ICC_IGRPEN0_EL1 : .bBitVec_64 .ICC_IGRPEN0_EL1 ∈ direct := inGroup23 (by decide)
theorem named_ICC_IGRPEN1_EL1_NS : .bBitVec_64 .ICC_IGRPEN1_EL1_NS ∈ direct := inGroup23 (by decide)
theorem named_ICC_IGRPEN1_EL1_S : .bBitVec_64 .ICC_IGRPEN1_EL1_S ∈ direct := inGroup23 (by decide)
theorem named_ICC_IGRPEN1_EL3 : .bBitVec_64 .ICC_IGRPEN1_EL3 ∈ direct := inGroup23 (by decide)
theorem named_ICC_MCTLR : .bBitVec_32 .ICC_MCTLR ∈ direct := inGroup23 (by decide)
theorem named_ICC_MGRPEN1 : .bBitVec_32 .ICC_MGRPEN1 ∈ direct := inGroup23 (by decide)
theorem named_ICC_MSRE : .bBitVec_32 .ICC_MSRE ∈ direct := inGroup23 (by decide)
theorem named_ICC_NMIAR1_EL1 : .bBitVec_64 .ICC_NMIAR1_EL1 ∈ direct := inGroup23 (by decide)
theorem named_ICC_PMR_EL1 : .bBitVec_64 .ICC_PMR_EL1 ∈ direct := inGroup23 (by decide)
theorem named_ICC_RPR_EL1 : .bBitVec_64 .ICC_RPR_EL1 ∈ direct := inGroup23 (by decide)
theorem named_ICC_SGI0R_EL1 : .bBitVec_64 .ICC_SGI0R_EL1 ∈ direct := inGroup23 (by decide)
theorem named_ICC_SGI1R_EL1 : .bBitVec_64 .ICC_SGI1R_EL1 ∈ direct := inGroup23 (by decide)
theorem named_ICC_SRE_EL1_NS : .bBitVec_64 .ICC_SRE_EL1_NS ∈ direct := inGroup23 (by decide)
theorem named_ICC_SRE_EL1_S : .bBitVec_64 .ICC_SRE_EL1_S ∈ direct := inGroup23 (by decide)
theorem named_ICC_SRE_EL2 : .bBitVec_64 .ICC_SRE_EL2 ∈ direct := inGroup23 (by decide)
theorem named_ICC_SRE_EL3 : .bBitVec_64 .ICC_SRE_EL3 ∈ direct := inGroup23 (by decide)
theorem named_ICH_AP0R_EL2 : .bVector_BitVec_64_4 .ICH_AP0R_EL2 ∈ direct := inGroup23 (by decide)
theorem named_ICH_AP1R_EL2 : .bVector_BitVec_64_4 .ICH_AP1R_EL2 ∈ direct := inGroup23 (by decide)
theorem named_ICH_EISR_EL2 : .bBitVec_64 .ICH_EISR_EL2 ∈ direct := inGroup23 (by decide)
theorem named_ICH_ELRSR_EL2 : .bBitVec_64 .ICH_ELRSR_EL2 ∈ direct := inGroup23 (by decide)
theorem named_ICH_HCR_EL2 : .bBitVec_64 .ICH_HCR_EL2 ∈ direct := inGroup23 (by decide)
theorem named_ICH_LR_EL2 : .bVector_BitVec_64_16 .ICH_LR_EL2 ∈ direct := inGroup23 (by decide)
theorem named_ICH_MISR_EL2 : .bBitVec_64 .ICH_MISR_EL2 ∈ direct := inGroup23 (by decide)
theorem named_ICH_VMCR_EL2 : .bBitVec_64 .ICH_VMCR_EL2 ∈ direct := inGroup23 (by decide)

private theorem inGroup24 {l : Loc} (h : l ∈ group24) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _
                    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))
theorem named_ICH_VTR_EL2 : .bBitVec_64 .ICH_VTR_EL2 ∈ direct := inGroup24 (by decide)
theorem named_ICV_AP0R_EL1 : .bVector_BitVec_64_4 .ICV_AP0R_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_AP1R_EL1 : .bVector_BitVec_64_4 .ICV_AP1R_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_BPR0_EL1 : .bBitVec_64 .ICV_BPR0_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_BPR1_EL1 : .bBitVec_64 .ICV_BPR1_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_CTLR_EL1 : .bBitVec_64 .ICV_CTLR_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_DIR_EL1 : .bBitVec_64 .ICV_DIR_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_EOIR0_EL1 : .bBitVec_64 .ICV_EOIR0_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_EOIR1_EL1 : .bBitVec_64 .ICV_EOIR1_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_HPPIR0_EL1 : .bBitVec_64 .ICV_HPPIR0_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_HPPIR1_EL1 : .bBitVec_64 .ICV_HPPIR1_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_IAR0_EL1 : .bBitVec_64 .ICV_IAR0_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_IAR1_EL1 : .bBitVec_64 .ICV_IAR1_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_IGRPEN0_EL1 : .bBitVec_64 .ICV_IGRPEN0_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_IGRPEN1_EL1 : .bBitVec_64 .ICV_IGRPEN1_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_NMIAR1_EL1 : .bBitVec_64 .ICV_NMIAR1_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_PMR_EL1 : .bBitVec_64 .ICV_PMR_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ICV_RPR_EL1 : .bBitVec_64 .ICV_RPR_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ID_AA64AFR0_EL1 : .bBitVec_64 .ID_AA64AFR0_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ID_AA64AFR1_EL1 : .bBitVec_64 .ID_AA64AFR1_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ID_AA64DFR0_EL1 : .bBitVec_64 .ID_AA64DFR0_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ID_AA64DFR1_EL1 : .bBitVec_64 .ID_AA64DFR1_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ID_AA64ISAR0_EL1 : .bBitVec_64 .ID_AA64ISAR0_EL1 ∈ direct := inGroup24 (by decide)
theorem named_ID_AA64ISAR1_EL1 : .bBitVec_64 .ID_AA64ISAR1_EL1 ∈ direct := inGroup24 (by decide)

private theorem inGroup25 {l : Loc} (h : l ∈ group25) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _
                   (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))
theorem named_ID_AA64ISAR2_EL1 : .bBitVec_64 .ID_AA64ISAR2_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64MMFR0_EL1 : .bBitVec_64 .ID_AA64MMFR0_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64MMFR1_EL1 : .bBitVec_64 .ID_AA64MMFR1_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64MMFR2_EL1 : .bBitVec_64 .ID_AA64MMFR2_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64MMFR3_EL1 : .bBitVec_64 .ID_AA64MMFR3_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64MMFR4_EL1 : .bBitVec_64 .ID_AA64MMFR4_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64PFR0_EL1 : .bBitVec_64 .ID_AA64PFR0_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64PFR1_EL1 : .bBitVec_64 .ID_AA64PFR1_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64PFR2_EL1 : .bBitVec_64 .ID_AA64PFR2_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64SMFR0_EL1 : .bBitVec_64 .ID_AA64SMFR0_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AA64ZFR0_EL1 : .bBitVec_64 .ID_AA64ZFR0_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_AFR0_EL1 : .bBitVec_64 .ID_AFR0_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_DFR0_EL1 : .bBitVec_64 .ID_DFR0_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_DFR1_EL1 : .bBitVec_64 .ID_DFR1_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_ISAR0_EL1 : .bBitVec_64 .ID_ISAR0_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_ISAR1_EL1 : .bBitVec_64 .ID_ISAR1_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_ISAR2_EL1 : .bBitVec_64 .ID_ISAR2_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_ISAR3_EL1 : .bBitVec_64 .ID_ISAR3_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_ISAR4_EL1 : .bBitVec_64 .ID_ISAR4_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_ISAR5_EL1 : .bBitVec_64 .ID_ISAR5_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_ISAR6_EL1 : .bBitVec_64 .ID_ISAR6_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_MMFR0_EL1 : .bBitVec_64 .ID_MMFR0_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_MMFR1_EL1 : .bBitVec_64 .ID_MMFR1_EL1 ∈ direct := inGroup25 (by decide)
theorem named_ID_MMFR2_EL1 : .bBitVec_64 .ID_MMFR2_EL1 ∈ direct := inGroup25 (by decide)

private theorem inGroup26 {l : Loc} (h : l ∈ group26) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))
theorem named_ID_MMFR3_EL1 : .bBitVec_64 .ID_MMFR3_EL1 ∈ direct := inGroup26 (by decide)
theorem named_ID_MMFR4_EL1 : .bBitVec_64 .ID_MMFR4_EL1 ∈ direct := inGroup26 (by decide)
theorem named_ID_MMFR5_EL1 : .bBitVec_64 .ID_MMFR5_EL1 ∈ direct := inGroup26 (by decide)
theorem named_ID_PFR0_EL1 : .bBitVec_64 .ID_PFR0_EL1 ∈ direct := inGroup26 (by decide)
theorem named_ID_PFR1_EL1 : .bBitVec_64 .ID_PFR1_EL1 ∈ direct := inGroup26 (by decide)
theorem named_ID_PFR2_EL1 : .bBitVec_64 .ID_PFR2_EL1 ∈ direct := inGroup26 (by decide)
theorem named_IFSR32_EL2 : .bBitVec_64 .IFSR32_EL2 ∈ direct := inGroup26 (by decide)
theorem named_IFSR_S : .bBitVec_32 .IFSR_S ∈ direct := inGroup26 (by decide)
theorem named_ISR_EL1 : .bBitVec_64 .ISR_EL1 ∈ direct := inGroup26 (by decide)
theorem named_JIDR : .bBitVec_32 .JIDR ∈ direct := inGroup26 (by decide)
theorem named_JMCR : .bBitVec_32 .JMCR ∈ direct := inGroup26 (by decide)
theorem named_JOSCR : .bBitVec_32 .JOSCR ∈ direct := inGroup26 (by decide)
theorem named_LORC_EL1 : .bBitVec_64 .LORC_EL1 ∈ direct := inGroup26 (by decide)
theorem named_LOREA_EL1 : .bBitVec_64 .LOREA_EL1 ∈ direct := inGroup26 (by decide)
theorem named_LORID_EL1 : .bBitVec_64 .LORID_EL1 ∈ direct := inGroup26 (by decide)
theorem named_LORN_EL1 : .bBitVec_64 .LORN_EL1 ∈ direct := inGroup26 (by decide)
theorem named_LORSA_EL1 : .bBitVec_64 .LORSA_EL1 ∈ direct := inGroup26 (by decide)
theorem named_MAIR2_EL1 : .bBitVec_64 .MAIR2_EL1 ∈ direct := inGroup26 (by decide)
theorem named_MAIR2_EL2 : .bBitVec_64 .MAIR2_EL2 ∈ direct := inGroup26 (by decide)
theorem named_MAIR2_EL3 : .bBitVec_64 .MAIR2_EL3 ∈ direct := inGroup26 (by decide)
theorem named_MAIR_EL1 : .bBitVec_64 .MAIR_EL1 ∈ direct := inGroup26 (by decide)
theorem named_MAIR_EL2 : .bBitVec_64 .MAIR_EL2 ∈ direct := inGroup26 (by decide)
theorem named_MAIR_EL3 : .bBitVec_64 .MAIR_EL3 ∈ direct := inGroup26 (by decide)
theorem named_MDCCINT_EL1 : .bBitVec_64 .MDCCINT_EL1 ∈ direct := inGroup26 (by decide)

private theorem inGroup27 {l : Loc} (h : l ∈ group27) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _
                 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))
theorem named_MDCCSR_EL0 : .bBitVec_64 .MDCCSR_EL0 ∈ direct := inGroup27 (by decide)
theorem named_MDCR_EL2 : .bBitVec_64 .MDCR_EL2 ∈ direct := inGroup27 (by decide)
theorem named_MDCR_EL3 : .bBitVec_64 .MDCR_EL3 ∈ direct := inGroup27 (by decide)
theorem named_MDRAR_EL1 : .bBitVec_64 .MDRAR_EL1 ∈ direct := inGroup27 (by decide)
theorem named_MDSCR_EL1 : .bBitVec_64 .MDSCR_EL1 ∈ direct := inGroup27 (by decide)
theorem named_MDSELR_EL1 : .bBitVec_64 .MDSELR_EL1 ∈ direct := inGroup27 (by decide)
theorem named_MECIDR_EL2 : .bBitVec_64 .MECIDR_EL2 ∈ direct := inGroup27 (by decide)
theorem named_MECID_A0_EL2 : .bBitVec_64 .MECID_A0_EL2 ∈ direct := inGroup27 (by decide)
theorem named_MECID_A1_EL2 : .bBitVec_64 .MECID_A1_EL2 ∈ direct := inGroup27 (by decide)
theorem named_MECID_P0_EL2 : .bBitVec_64 .MECID_P0_EL2 ∈ direct := inGroup27 (by decide)
theorem named_MECID_P1_EL2 : .bBitVec_64 .MECID_P1_EL2 ∈ direct := inGroup27 (by decide)
theorem named_MECID_RL_A_EL3 : .bBitVec_64 .MECID_RL_A_EL3 ∈ direct := inGroup27 (by decide)
theorem named_MFAR_EL3 : .bBitVec_64 .MFAR_EL3 ∈ direct := inGroup27 (by decide)
theorem named_MIDR_EL1 : .bBitVec_64 .MIDR_EL1 ∈ direct := inGroup27 (by decide)
theorem named_MPAM0_EL1 : .bBitVec_64 .MPAM0_EL1 ∈ direct := inGroup27 (by decide)
theorem named_MPAM2_EL2 : .bBitVec_64 .MPAM2_EL2 ∈ direct := inGroup27 (by decide)
theorem named_MPAMHCR_EL2 : .bBitVec_64 .MPAMHCR_EL2 ∈ direct := inGroup27 (by decide)
theorem named_MPAMIDR_EL1 : .bBitVec_64 .MPAMIDR_EL1 ∈ direct := inGroup27 (by decide)
theorem named_MPAMSM_EL1 : .bBitVec_64 .MPAMSM_EL1 ∈ direct := inGroup27 (by decide)
theorem named_MPAMVPMV_EL2 : .bBitVec_64 .MPAMVPMV_EL2 ∈ direct := inGroup27 (by decide)
theorem named_MPIDR_EL1 : .bBitVec_64 .MPIDR_EL1 ∈ direct := inGroup27 (by decide)
theorem named_MVBAR : .bBitVec_32 .MVBAR ∈ direct := inGroup27 (by decide)
theorem named_MVFR0_EL1 : .bBitVec_64 .MVFR0_EL1 ∈ direct := inGroup27 (by decide)
theorem named_MVFR1_EL1 : .bBitVec_64 .MVFR1_EL1 ∈ direct := inGroup27 (by decide)

private theorem inGroup28 {l : Loc} (h : l ∈ group28) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))
theorem named_MVFR2_EL1 : .bBitVec_64 .MVFR2_EL1 ∈ direct := inGroup28 (by decide)
theorem named_NMRR_S : .bBitVec_32 .NMRR_S ∈ direct := inGroup28 (by decide)
theorem named_NSACR : .bBitVec_32 .NSACR ∈ direct := inGroup28 (by decide)
theorem named_NUM_AMU_CG0_MONITORS : .bInt .NUM_AMU_CG0_MONITORS ∈ direct := inGroup28 (by decide)
theorem named_NUM_AMU_CG1_MONITORS : .bInt .NUM_AMU_CG1_MONITORS ∈ direct := inGroup28 (by decide)
theorem named_NUM_AMU_COUNTER_GROUPS : .bInt .NUM_AMU_COUNTER_GROUPS ∈ direct :=
  inGroup28 (by decide)
theorem named_NUM_BRBE_RECORDS : .bInt .NUM_BRBE_RECORDS ∈ direct := inGroup28 (by decide)
theorem named_NUM_BREAKPOINTS : .bInt .NUM_BREAKPOINTS ∈ direct := inGroup28 (by decide)
theorem named_NUM_GIC_LIST_REGS : .bInt .NUM_GIC_LIST_REGS ∈ direct := inGroup28 (by decide)
theorem named_NUM_GIC_PREEMPTION_BITS : .bInt .NUM_GIC_PREEMPTION_BITS ∈ direct :=
  inGroup28 (by decide)
theorem named_NUM_GIC_PRIORITY_BITS : .bInt .NUM_GIC_PRIORITY_BITS ∈ direct := inGroup28 (by decide)
theorem named_NUM_PMU_COUNTERS : .bInt .NUM_PMU_COUNTERS ∈ direct := inGroup28 (by decide)
theorem named_NUM_WATCHPOINTS : .bInt .NUM_WATCHPOINTS ∈ direct := inGroup28 (by decide)
theorem named_OSDLR_EL1 : .bBitVec_64 .OSDLR_EL1 ∈ direct := inGroup28 (by decide)
theorem named_OSDTRRX_EL1 : .bBitVec_64 .OSDTRRX_EL1 ∈ direct := inGroup28 (by decide)
theorem named_OSDTRTX_EL1 : .bBitVec_64 .OSDTRTX_EL1 ∈ direct := inGroup28 (by decide)
theorem named_OSECCR_EL1 : .bBitVec_64 .OSECCR_EL1 ∈ direct := inGroup28 (by decide)
theorem named_OSLAR_EL1 : .bBitVec_64 .OSLAR_EL1 ∈ direct := inGroup28 (by decide)
theorem named_OSLSR_EL1 : .bBitVec_64 .OSLSR_EL1 ∈ direct := inGroup28 (by decide)
theorem named_PAR_NS : .bBitVec_64 .PAR_NS ∈ direct := inGroup28 (by decide)
theorem named_PAR_S : .bBitVec_64 .PAR_S ∈ direct := inGroup28 (by decide)
theorem named_PFAR_EL1 : .bBitVec_64 .PFAR_EL1 ∈ direct := inGroup28 (by decide)
theorem named_PFAR_EL2 : .bBitVec_64 .PFAR_EL2 ∈ direct := inGroup28 (by decide)
theorem named_PIRE0_EL1 : .bBitVec_64 .PIRE0_EL1 ∈ direct := inGroup28 (by decide)

private theorem inGroup29 {l : Loc} (h : l ∈ group29) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _
               (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))
theorem named_PIRE0_EL2 : .bBitVec_64 .PIRE0_EL2 ∈ direct := inGroup29 (by decide)
theorem named_PIR_EL1 : .bBitVec_64 .PIR_EL1 ∈ direct := inGroup29 (by decide)
theorem named_PIR_EL2 : .bBitVec_64 .PIR_EL2 ∈ direct := inGroup29 (by decide)
theorem named_PIR_EL3 : .bBitVec_64 .PIR_EL3 ∈ direct := inGroup29 (by decide)
theorem named_PMAUTHSTATUS : .bBitVec_32 .PMAUTHSTATUS ∈ direct := inGroup29 (by decide)
theorem named_PMBIDR_EL1 : .bBitVec_64 .PMBIDR_EL1 ∈ direct := inGroup29 (by decide)
theorem named_PMBLIMITR_EL1 : .bBitVec_64 .PMBLIMITR_EL1 ∈ direct := inGroup29 (by decide)
theorem named_PMBSR_EL1 : .bBitVec_64 .PMBSR_EL1 ∈ direct := inGroup29 (by decide)
theorem named_PMCCFILTR_EL0 : .bBitVec_64 .PMCCFILTR_EL0 ∈ direct := inGroup29 (by decide)
theorem named_PMCEID0_EL0 : .bBitVec_64 .PMCEID0_EL0 ∈ direct := inGroup29 (by decide)
theorem named_PMCEID1_EL0 : .bBitVec_64 .PMCEID1_EL0 ∈ direct := inGroup29 (by decide)
theorem named_PMCFGR : .bBitVec_64 .PMCFGR ∈ direct := inGroup29 (by decide)
theorem named_PMCGCR0 : .bBitVec_32 .PMCGCR0 ∈ direct := inGroup29 (by decide)
theorem named_PMCIDR0 : .bBitVec_32 .PMCIDR0 ∈ direct := inGroup29 (by decide)
theorem named_PMCIDR1 : .bBitVec_32 .PMCIDR1 ∈ direct := inGroup29 (by decide)
theorem named_PMCIDR2 : .bBitVec_32 .PMCIDR2 ∈ direct := inGroup29 (by decide)
theorem named_PMCIDR3 : .bBitVec_32 .PMCIDR3 ∈ direct := inGroup29 (by decide)
theorem named_PMCNTENCLR_EL0 : .bBitVec_64 .PMCNTENCLR_EL0 ∈ direct := inGroup29 (by decide)
theorem named_PMCNTENSET_EL0 : .bBitVec_64 .PMCNTENSET_EL0 ∈ direct := inGroup29 (by decide)
theorem named_PMCR_EL0 : .bBitVec_64 .PMCR_EL0 ∈ direct := inGroup29 (by decide)
theorem named_PMDEVID : .bBitVec_32 .PMDEVID ∈ direct := inGroup29 (by decide)
theorem named_PMDEVTYPE : .bBitVec_32 .PMDEVTYPE ∈ direct := inGroup29 (by decide)
theorem named_PMECR_EL1 : .bBitVec_64 .PMECR_EL1 ∈ direct := inGroup29 (by decide)
theorem named_PMEVCNTR_EL0 : .bVector_BitVec_64_32 .PMEVCNTR_EL0 ∈ direct := inGroup29 (by decide)

private theorem inGroup30 {l : Loc} (h : l ∈ group30) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))
theorem named_PMEVTYPER_EL0 : .bVector_BitVec_64_32 .PMEVTYPER_EL0 ∈ direct := inGroup30 (by decide)
theorem named_PMICFILTR_EL0 : .bBitVec_64 .PMICFILTR_EL0 ∈ direct := inGroup30 (by decide)
theorem named_PMIIDR : .bBitVec_64 .PMIIDR ∈ direct := inGroup30 (by decide)
theorem named_PMINTENCLR_EL1 : .bBitVec_64 .PMINTENCLR_EL1 ∈ direct := inGroup30 (by decide)
theorem named_PMINTENSET_EL1 : .bBitVec_64 .PMINTENSET_EL1 ∈ direct := inGroup30 (by decide)
theorem named_PMITCTRL : .bBitVec_32 .PMITCTRL ∈ direct := inGroup30 (by decide)
theorem named_PMLAR : .bBitVec_32 .PMLAR ∈ direct := inGroup30 (by decide)
theorem named_PMLSR : .bBitVec_32 .PMLSR ∈ direct := inGroup30 (by decide)
theorem named_PMMIR : .bBitVec_32 .PMMIR ∈ direct := inGroup30 (by decide)
theorem named_PMMIR_EL1 : .bBitVec_64 .PMMIR_EL1 ∈ direct := inGroup30 (by decide)
theorem named_PMOVSCLR_EL0 : .bBitVec_64 .PMOVSCLR_EL0 ∈ direct := inGroup30 (by decide)
theorem named_PMOVSSET_EL0 : .bBitVec_64 .PMOVSSET_EL0 ∈ direct := inGroup30 (by decide)
theorem named_PMPCSCTL : .bBitVec_64 .PMPCSCTL ∈ direct := inGroup30 (by decide)
theorem named_PMPCSR : .bBitVec_64 .PMPCSR ∈ direct := inGroup30 (by decide)
theorem named_PMPIDR0 : .bBitVec_32 .PMPIDR0 ∈ direct := inGroup30 (by decide)
theorem named_PMPIDR1 : .bBitVec_32 .PMPIDR1 ∈ direct := inGroup30 (by decide)
theorem named_PMPIDR2 : .bBitVec_32 .PMPIDR2 ∈ direct := inGroup30 (by decide)
theorem named_PMPIDR3 : .bBitVec_32 .PMPIDR3 ∈ direct := inGroup30 (by decide)
theorem named_PMPIDR4 : .bBitVec_32 .PMPIDR4 ∈ direct := inGroup30 (by decide)
theorem named_PMSCR_EL1 : .bBitVec_64 .PMSCR_EL1 ∈ direct := inGroup30 (by decide)
theorem named_PMSCR_EL2 : .bBitVec_64 .PMSCR_EL2 ∈ direct := inGroup30 (by decide)
theorem named_PMSELR_EL0 : .bBitVec_64 .PMSELR_EL0 ∈ direct := inGroup30 (by decide)
theorem named_PMSEVFR_EL1 : .bBitVec_64 .PMSEVFR_EL1 ∈ direct := inGroup30 (by decide)
theorem named_PMSFCR_EL1 : .bBitVec_64 .PMSFCR_EL1 ∈ direct := inGroup30 (by decide)

private theorem inGroup31 {l : Loc} (h : l ∈ group31) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _
             (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))
theorem named_PMSICR_EL1 : .bBitVec_64 .PMSICR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_PMSIDR_EL1 : .bBitVec_64 .PMSIDR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_PMSIRR_EL1 : .bBitVec_64 .PMSIRR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_PMSLATFR_EL1 : .bBitVec_64 .PMSLATFR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_PMSNEVFR_EL1 : .bBitVec_64 .PMSNEVFR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_PMSSCR_EL1 : .bBitVec_64 .PMSSCR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_PMSWINC_EL0 : .bBitVec_64 .PMSWINC_EL0 ∈ direct := inGroup31 (by decide)
theorem named_PMUACR_EL1 : .bBitVec_64 .PMUACR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_PMUSERENR_EL0 : .bBitVec_64 .PMUSERENR_EL0 ∈ direct := inGroup31 (by decide)
theorem named_PMVCIDSR : .bBitVec_64 .PMVCIDSR ∈ direct := inGroup31 (by decide)
theorem named_PMVIDSR : .bBitVec_32 .PMVIDSR ∈ direct := inGroup31 (by decide)
theorem named_PMXEVCNTR_EL0 : .bBitVec_64 .PMXEVCNTR_EL0 ∈ direct := inGroup31 (by decide)
theorem named_PMZR_EL0 : .bBitVec_64 .PMZR_EL0 ∈ direct := inGroup31 (by decide)
theorem named_PRRR_S : .bBitVec_32 .PRRR_S ∈ direct := inGroup31 (by decide)
theorem named_PhysicalCount : .field .PhysicalCount ∈ direct := inGroup31 (by decide)
theorem named_RCWMASK_EL1 : .bBitVec_128 .RCWMASK_EL1 ∈ direct := inGroup31 (by decide)
theorem named_RCWSMASK_EL1 : .bBitVec_128 .RCWSMASK_EL1 ∈ direct := inGroup31 (by decide)
theorem named_RGSR_EL1 : .bBitVec_64 .RGSR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_RMR_EL1 : .bBitVec_64 .RMR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_RMR_EL2 : .bBitVec_64 .RMR_EL2 ∈ direct := inGroup31 (by decide)
theorem named_RMR_EL3 : .bBitVec_64 .RMR_EL3 ∈ direct := inGroup31 (by decide)
theorem named_RVBAR : .bBitVec_32 .RVBAR ∈ direct := inGroup31 (by decide)
theorem named_RVBAR_EL1 : .bBitVec_64 .RVBAR_EL1 ∈ direct := inGroup31 (by decide)
theorem named_RVBAR_EL2 : .bBitVec_64 .RVBAR_EL2 ∈ direct := inGroup31 (by decide)

private theorem inGroup32 {l : Loc} (h : l ∈ group32) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))
theorem named_RVBAR_EL3 : .bBitVec_64 .RVBAR_EL3 ∈ direct := inGroup32 (by decide)
theorem named_Records_INF : .bVector_BitVec_64_64 .Records_INF ∈ direct := inGroup32 (by decide)
theorem named_Records_SRC : .bVector_BitVec_64_64 .Records_SRC ∈ direct := inGroup32 (by decide)
theorem named_Records_TGT : .bVector_BitVec_64_64 .Records_TGT ∈ direct := inGroup32 (by decide)
theorem named_SCR : .bBitVec_32 .SCR ∈ direct := inGroup32 (by decide)
theorem named_SCR_EL3 : .bBitVec_64 .SCR_EL3 ∈ direct := inGroup32 (by decide)
theorem named_SCTLR2_EL1 : .bBitVec_64 .SCTLR2_EL1 ∈ direct := inGroup32 (by decide)
theorem named_SCTLR2_EL2 : .bBitVec_64 .SCTLR2_EL2 ∈ direct := inGroup32 (by decide)
theorem named_SCTLR2_EL3 : .bBitVec_64 .SCTLR2_EL3 ∈ direct := inGroup32 (by decide)
theorem named_SCTLR_EL1 : .bBitVec_64 .SCTLR_EL1 ∈ direct := inGroup32 (by decide)
theorem named_SCTLR_EL2 : .bBitVec_64 .SCTLR_EL2 ∈ direct := inGroup32 (by decide)
theorem named_SCTLR_EL3 : .bBitVec_64 .SCTLR_EL3 ∈ direct := inGroup32 (by decide)
theorem named_SCTLR_S : .bBitVec_32 .SCTLR_S ∈ direct := inGroup32 (by decide)
theorem named_SDCR : .bBitVec_32 .SDCR ∈ direct := inGroup32 (by decide)
theorem named_SDER32_EL2 : .bBitVec_64 .SDER32_EL2 ∈ direct := inGroup32 (by decide)
theorem named_SMCR_EL1 : .bBitVec_64 .SMCR_EL1 ∈ direct := inGroup32 (by decide)
theorem named_SMCR_EL2 : .bBitVec_64 .SMCR_EL2 ∈ direct := inGroup32 (by decide)
theorem named_SMCR_EL3 : .bBitVec_64 .SMCR_EL3 ∈ direct := inGroup32 (by decide)
theorem named_SMCR_EL3_LEN_VALUE : .bInt .SMCR_EL3_LEN_VALUE ∈ direct := inGroup32 (by decide)
theorem named_SMIDR_EL1 : .bBitVec_64 .SMIDR_EL1 ∈ direct := inGroup32 (by decide)
theorem named_SMPRI_EL1 : .bBitVec_64 .SMPRI_EL1 ∈ direct := inGroup32 (by decide)
theorem named_SPMACCESSR_EL1 : .bBitVec_64 .SPMACCESSR_EL1 ∈ direct := inGroup32 (by decide)
theorem named_SPMACCESSR_EL2 : .bBitVec_64 .SPMACCESSR_EL2 ∈ direct := inGroup32 (by decide)
theorem named_SPMACCESSR_EL3 : .bBitVec_64 .SPMACCESSR_EL3 ∈ direct := inGroup32 (by decide)

private theorem inGroup33 {l : Loc} (h : l ∈ group33) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))
theorem named_SPMSELR_EL0 : .bBitVec_64 .SPMSELR_EL0 ∈ direct := inGroup33 (by decide)
theorem named_SPSR_EL1 : .bBitVec_64 .SPSR_EL1 ∈ direct := inGroup33 (by decide)
theorem named_SPSR_EL2 : .bBitVec_64 .SPSR_EL2 ∈ direct := inGroup33 (by decide)
theorem named_SPSR_EL3 : .bBitVec_64 .SPSR_EL3 ∈ direct := inGroup33 (by decide)
theorem named_SPSR_abt : .bBitVec_64 .SPSR_abt ∈ direct := inGroup33 (by decide)
theorem named_SPSR_fiq : .bBitVec_64 .SPSR_fiq ∈ direct := inGroup33 (by decide)
theorem named_SPSR_irq : .bBitVec_64 .SPSR_irq ∈ direct := inGroup33 (by decide)
theorem named_SPSR_und : .bBitVec_64 .SPSR_und ∈ direct := inGroup33 (by decide)
theorem named_TCR2_EL1 : .bBitVec_64 .TCR2_EL1 ∈ direct := inGroup33 (by decide)
theorem named_TCR2_EL2 : .bBitVec_64 .TCR2_EL2 ∈ direct := inGroup33 (by decide)
theorem named_TCR_EL1 : .bBitVec_64 .TCR_EL1 ∈ direct := inGroup33 (by decide)
theorem named_TCR_EL2 : .bBitVec_64 .TCR_EL2 ∈ direct := inGroup33 (by decide)
theorem named_TCR_EL3 : .bBitVec_64 .TCR_EL3 ∈ direct := inGroup33 (by decide)
theorem named_TFSRE0_EL1 : .bBitVec_64 .TFSRE0_EL1 ∈ direct := inGroup33 (by decide)
theorem named_TFSR_EL1 : .bBitVec_64 .TFSR_EL1 ∈ direct := inGroup33 (by decide)
theorem named_TFSR_EL2 : .bBitVec_64 .TFSR_EL2 ∈ direct := inGroup33 (by decide)
theorem named_TFSR_EL3 : .bBitVec_64 .TFSR_EL3 ∈ direct := inGroup33 (by decide)
theorem named_TLBTR : .bBitVec_32 .TLBTR ∈ direct := inGroup33 (by decide)
theorem named_TRFCR_EL1 : .bBitVec_64 .TRFCR_EL1 ∈ direct := inGroup33 (by decide)
theorem named_TRFCR_EL2 : .bBitVec_64 .TRFCR_EL2 ∈ direct := inGroup33 (by decide)
theorem named_TSTATE : .field .TSTATE ∈ direct := inGroup33 (by decide)
theorem named_TTBCR2_S : .bBitVec_32 .TTBCR2_S ∈ direct := inGroup33 (by decide)
theorem named_TTBCR_S : .bBitVec_32 .TTBCR_S ∈ direct := inGroup33 (by decide)
theorem named_TTBR0_EL3 : .bBitVec_64 .TTBR0_EL3 ∈ direct := inGroup33 (by decide)

private theorem inGroup34 {l : Loc} (h : l ∈ group34) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))
theorem named_TTBR0_NS : .bBitVec_64 .TTBR0_NS ∈ direct := inGroup34 (by decide)
theorem named_TTBR0_S : .bBitVec_64 .TTBR0_S ∈ direct := inGroup34 (by decide)
theorem named_TTBR1_EL2 : .bBitVec_128 .TTBR1_EL2 ∈ direct := inGroup34 (by decide)
theorem named_TTBR1_NS : .bBitVec_64 .TTBR1_NS ∈ direct := inGroup34 (by decide)
theorem named_TTBR1_S : .bBitVec_64 .TTBR1_S ∈ direct := inGroup34 (by decide)
theorem named_VBAR_EL1 : .bBitVec_64 .VBAR_EL1 ∈ direct := inGroup34 (by decide)
theorem named_VBAR_EL2 : .bBitVec_64 .VBAR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VBAR_EL3 : .bBitVec_64 .VBAR_EL3 ∈ direct := inGroup34 (by decide)
theorem named_VBAR_S : .bBitVec_32 .VBAR_S ∈ direct := inGroup34 (by decide)
theorem named_VDISR_EL2 : .bBitVec_64 .VDISR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VMECID_A_EL2 : .bBitVec_64 .VMECID_A_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VMECID_P_EL2 : .bBitVec_64 .VMECID_P_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VMPIDR_EL2 : .bBitVec_64 .VMPIDR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VNCR_EL2 : .bBitVec_64 .VNCR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VPIDR_EL2 : .bBitVec_64 .VPIDR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VSESR_EL2 : .bBitVec_64 .VSESR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VSTCR_EL2 : .bBitVec_64 .VSTCR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VSTTBR_EL2 : .bBitVec_64 .VSTTBR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VTCR_EL2 : .bBitVec_64 .VTCR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_VTTBR : .bBitVec_64 .VTTBR ∈ direct := inGroup34 (by decide)
theorem named_VariantImplemented : .field .VariantImplemented ∈ direct := inGroup34 (by decide)
theorem named_ZCR_EL1 : .bBitVec_64 .ZCR_EL1 ∈ direct := inGroup34 (by decide)
theorem named_ZCR_EL2 : .bBitVec_64 .ZCR_EL2 ∈ direct := inGroup34 (by decide)
theorem named_ZCR_EL3 : .bBitVec_64 .ZCR_EL3 ∈ direct := inGroup34 (by decide)

private theorem inGroup35 {l : Loc} (h : l ∈ group35) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))
theorem named_ZCR_EL3_LEN_VALUE : .bInt .ZCR_EL3_LEN_VALUE ∈ direct := inGroup35 (by decide)
theorem named__AMCFGR : .bBitVec_32 ._AMCFGR ∈ direct := inGroup35 (by decide)
theorem named__AMCGCR : .bBitVec_32 ._AMCGCR ∈ direct := inGroup35 (by decide)
theorem named__AMCNTENCLR0 : .bBitVec_32 ._AMCNTENCLR0 ∈ direct := inGroup35 (by decide)
theorem named__AMCNTENCLR1 : .bBitVec_32 ._AMCNTENCLR1 ∈ direct := inGroup35 (by decide)
theorem named__AMCNTENSET0 : .bBitVec_32 ._AMCNTENSET0 ∈ direct := inGroup35 (by decide)
theorem named__AMCNTENSET1 : .bBitVec_32 ._AMCNTENSET1 ∈ direct := inGroup35 (by decide)
theorem named__AMCR : .bBitVec_32 ._AMCR ∈ direct := inGroup35 (by decide)
theorem named__AMEVCNTR0_EL0 : .bVector_BitVec_64_4 ._AMEVCNTR0_EL0 ∈ direct :=
  inGroup35 (by decide)
theorem named__AMUSERENR : .bBitVec_32 ._AMUSERENR ∈ direct := inGroup35 (by decide)
theorem named__CCSIDR : .bBitVec_32 ._CCSIDR ∈ direct := inGroup35 (by decide)
theorem named__CCSIDR2 : .bBitVec_32 ._CCSIDR2 ∈ direct := inGroup35 (by decide)
theorem named__CLIDR : .bBitVec_32 ._CLIDR ∈ direct := inGroup35 (by decide)
theorem named__CNTHCTL : .bBitVec_32 ._CNTHCTL ∈ direct := inGroup35 (by decide)
theorem named__CNTHPS_CTL : .bBitVec_32 ._CNTHPS_CTL ∈ direct := inGroup35 (by decide)
theorem named__CNTHP_CTL : .bBitVec_32 ._CNTHP_CTL ∈ direct := inGroup35 (by decide)
theorem named__CNTHVS_CTL : .bBitVec_32 ._CNTHVS_CTL ∈ direct := inGroup35 (by decide)
theorem named__CNTHV_CTL : .bBitVec_32 ._CNTHV_CTL ∈ direct := inGroup35 (by decide)
theorem named__CNTKCTL : .bBitVec_32 ._CNTKCTL ∈ direct := inGroup35 (by decide)
theorem named__CNTP_CTL_NS : .bBitVec_32 ._CNTP_CTL_NS ∈ direct := inGroup35 (by decide)
theorem named__CNTVOFF : .bBitVec_64 ._CNTVOFF ∈ direct := inGroup35 (by decide)
theorem named__CNTV_CTL : .bBitVec_32 ._CNTV_CTL ∈ direct := inGroup35 (by decide)
theorem named__CPACR : .bBitVec_32 ._CPACR ∈ direct := inGroup35 (by decide)
theorem named__CSSELR_NS : .bBitVec_32 ._CSSELR_NS ∈ direct := inGroup35 (by decide)

private theorem inGroup36 {l : Loc} (h : l ∈ group36) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))
theorem named__CTR : .bBitVec_32 ._CTR ∈ direct := inGroup36 (by decide)
theorem named__ConfigReg : .bBitVec_32 ._ConfigReg ∈ direct := inGroup36 (by decide)
theorem named__DBGAUTHSTATUS : .bBitVec_32 ._DBGAUTHSTATUS ∈ direct := inGroup36 (by decide)
theorem named__DBGCLAIMCLR : .bBitVec_32 ._DBGCLAIMCLR ∈ direct := inGroup36 (by decide)
theorem named__DBGCLAIMSET : .bBitVec_32 ._DBGCLAIMSET ∈ direct := inGroup36 (by decide)
theorem named__DBGDCCINT : .bBitVec_32 ._DBGDCCINT ∈ direct := inGroup36 (by decide)
theorem named__DBGDRAR : .bBitVec_64 ._DBGDRAR ∈ direct := inGroup36 (by decide)
theorem named__DBGDSCRext : .bBitVec_32 ._DBGDSCRext ∈ direct := inGroup36 (by decide)
theorem named__DBGDSCRint : .bBitVec_32 ._DBGDSCRint ∈ direct := inGroup36 (by decide)
theorem named__DBGDTR_EL0 : .bBitVec_64 ._DBGDTR_EL0 ∈ direct := inGroup36 (by decide)
theorem named__DBGOSDLR : .bBitVec_32 ._DBGOSDLR ∈ direct := inGroup36 (by decide)
theorem named__DBGOSLSR : .bBitVec_32 ._DBGOSLSR ∈ direct := inGroup36 (by decide)
theorem named__DBGPRCR : .bBitVec_32 ._DBGPRCR ∈ direct := inGroup36 (by decide)
theorem named__DBGVCR : .bBitVec_32 ._DBGVCR ∈ direct := inGroup36 (by decide)
theorem named__DFSR_NS : .bBitVec_32 ._DFSR_NS ∈ direct := inGroup36 (by decide)
theorem named__DISR : .bBitVec_32 ._DISR ∈ direct := inGroup36 (by decide)
theorem named__DSPSR2 : .bBitVec_32 ._DSPSR2 ∈ direct := inGroup36 (by decide)
theorem named__EDECCR : .bBitVec_32 ._EDECCR ∈ direct := inGroup36 (by decide)
theorem named__EDSCR : .bBitVec_32 ._EDSCR ∈ direct := inGroup36 (by decide)
theorem named__EDSCR2 : .bBitVec_32 ._EDSCR2 ∈ direct := inGroup36 (by decide)
theorem named__ERRIDR : .bBitVec_32 ._ERRIDR ∈ direct := inGroup36 (by decide)
theorem named__ERRSELR : .bBitVec_32 ._ERRSELR ∈ direct := inGroup36 (by decide)
theorem named__FPEXC : .bBitVec_32 ._FPEXC ∈ direct := inGroup36 (by decide)
theorem named__FPSCR : .bBitVec_32 ._FPSCR ∈ direct := inGroup36 (by decide)

private theorem inGroup37 {l : Loc} (h : l ∈ group37) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))
theorem named__HCPTR : .bBitVec_32 ._HCPTR ∈ direct := inGroup37 (by decide)
theorem named__HCR : .bBitVec_32 ._HCR ∈ direct := inGroup37 (by decide)
theorem named__HCR2 : .bBitVec_32 ._HCR2 ∈ direct := inGroup37 (by decide)
theorem named__HDCR : .bBitVec_32 ._HDCR ∈ direct := inGroup37 (by decide)
theorem named__HPFAR : .bBitVec_32 ._HPFAR ∈ direct := inGroup37 (by decide)
theorem named__HRMR : .bBitVec_32 ._HRMR ∈ direct := inGroup37 (by decide)
theorem named__HSCTLR : .bBitVec_32 ._HSCTLR ∈ direct := inGroup37 (by decide)
theorem named__HSTR : .bBitVec_32 ._HSTR ∈ direct := inGroup37 (by decide)
theorem named__HTCR : .bBitVec_32 ._HTCR ∈ direct := inGroup37 (by decide)
theorem named__HTRFCR : .bBitVec_32 ._HTRFCR ∈ direct := inGroup37 (by decide)
theorem named__HVBAR : .bBitVec_32 ._HVBAR ∈ direct := inGroup37 (by decide)
theorem named__ICC_ASGI1R : .bBitVec_64 ._ICC_ASGI1R ∈ direct := inGroup37 (by decide)
theorem named__ICC_BPR0 : .bBitVec_32 ._ICC_BPR0 ∈ direct := inGroup37 (by decide)
theorem named__ICC_BPR1_NS : .bBitVec_32 ._ICC_BPR1_NS ∈ direct := inGroup37 (by decide)
theorem named__ICC_BPR1_S : .bBitVec_32 ._ICC_BPR1_S ∈ direct := inGroup37 (by decide)
theorem named__ICC_CTLR_NS : .bBitVec_32 ._ICC_CTLR_NS ∈ direct := inGroup37 (by decide)
theorem named__ICC_CTLR_S : .bBitVec_32 ._ICC_CTLR_S ∈ direct := inGroup37 (by decide)
theorem named__ICC_DIR : .bBitVec_32 ._ICC_DIR ∈ direct := inGroup37 (by decide)
theorem named__ICC_EOIR0 : .bBitVec_32 ._ICC_EOIR0 ∈ direct := inGroup37 (by decide)
theorem named__ICC_EOIR1 : .bBitVec_32 ._ICC_EOIR1 ∈ direct := inGroup37 (by decide)
theorem named__ICC_HPPIR0 : .bBitVec_32 ._ICC_HPPIR0 ∈ direct := inGroup37 (by decide)
theorem named__ICC_HPPIR1 : .bBitVec_32 ._ICC_HPPIR1 ∈ direct := inGroup37 (by decide)
theorem named__ICC_HSRE : .bBitVec_32 ._ICC_HSRE ∈ direct := inGroup37 (by decide)
theorem named__ICC_IAR0 : .bBitVec_32 ._ICC_IAR0 ∈ direct := inGroup37 (by decide)

private theorem inGroup38 {l : Loc} (h : l ∈ group38) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
theorem named__ICC_IAR1 : .bBitVec_32 ._ICC_IAR1 ∈ direct := inGroup38 (by decide)
theorem named__ICC_IGRPEN0 : .bBitVec_32 ._ICC_IGRPEN0 ∈ direct := inGroup38 (by decide)
theorem named__ICC_IGRPEN1_NS : .bBitVec_32 ._ICC_IGRPEN1_NS ∈ direct := inGroup38 (by decide)
theorem named__ICC_IGRPEN1_S : .bBitVec_32 ._ICC_IGRPEN1_S ∈ direct := inGroup38 (by decide)
theorem named__ICC_PMR : .bBitVec_32 ._ICC_PMR ∈ direct := inGroup38 (by decide)
theorem named__ICC_RPR : .bBitVec_32 ._ICC_RPR ∈ direct := inGroup38 (by decide)
theorem named__ICC_SGI0R : .bBitVec_64 ._ICC_SGI0R ∈ direct := inGroup38 (by decide)
theorem named__ICC_SGI1R : .bBitVec_64 ._ICC_SGI1R ∈ direct := inGroup38 (by decide)
theorem named__ICC_SRE_NS : .bBitVec_32 ._ICC_SRE_NS ∈ direct := inGroup38 (by decide)
theorem named__ICC_SRE_S : .bBitVec_32 ._ICC_SRE_S ∈ direct := inGroup38 (by decide)
theorem named__ICH_EISR : .bBitVec_32 ._ICH_EISR ∈ direct := inGroup38 (by decide)
theorem named__ICH_ELRSR : .bBitVec_32 ._ICH_ELRSR ∈ direct := inGroup38 (by decide)
theorem named__ICH_HCR : .bBitVec_32 ._ICH_HCR ∈ direct := inGroup38 (by decide)
theorem named__ICH_MISR : .bBitVec_32 ._ICH_MISR ∈ direct := inGroup38 (by decide)
theorem named__ICH_VMCR : .bBitVec_32 ._ICH_VMCR ∈ direct := inGroup38 (by decide)
theorem named__ICH_VTR : .bBitVec_32 ._ICH_VTR ∈ direct := inGroup38 (by decide)
theorem named__ICV_BPR0 : .bBitVec_32 ._ICV_BPR0 ∈ direct := inGroup38 (by decide)
theorem named__ICV_BPR1 : .bBitVec_32 ._ICV_BPR1 ∈ direct := inGroup38 (by decide)
theorem named__ICV_CTLR : .bBitVec_32 ._ICV_CTLR ∈ direct := inGroup38 (by decide)
theorem named__ICV_DIR : .bBitVec_32 ._ICV_DIR ∈ direct := inGroup38 (by decide)
theorem named__ICV_EOIR0 : .bBitVec_32 ._ICV_EOIR0 ∈ direct := inGroup38 (by decide)
theorem named__ICV_EOIR1 : .bBitVec_32 ._ICV_EOIR1 ∈ direct := inGroup38 (by decide)
theorem named__ICV_HPPIR0 : .bBitVec_32 ._ICV_HPPIR0 ∈ direct := inGroup38 (by decide)
theorem named__ICV_HPPIR1 : .bBitVec_32 ._ICV_HPPIR1 ∈ direct := inGroup38 (by decide)

private theorem inGroup39 {l : Loc} (h : l ∈ group39) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
theorem named__ICV_IAR0 : .bBitVec_32 ._ICV_IAR0 ∈ direct := inGroup39 (by decide)
theorem named__ICV_IAR1 : .bBitVec_32 ._ICV_IAR1 ∈ direct := inGroup39 (by decide)
theorem named__ICV_IGRPEN0 : .bBitVec_32 ._ICV_IGRPEN0 ∈ direct := inGroup39 (by decide)
theorem named__ICV_IGRPEN1 : .bBitVec_32 ._ICV_IGRPEN1 ∈ direct := inGroup39 (by decide)
theorem named__ICV_PMR : .bBitVec_32 ._ICV_PMR ∈ direct := inGroup39 (by decide)
theorem named__ICV_RPR : .bBitVec_32 ._ICV_RPR ∈ direct := inGroup39 (by decide)
theorem named__ID_AFR0 : .bBitVec_32 ._ID_AFR0 ∈ direct := inGroup39 (by decide)
theorem named__ID_DFR0 : .bBitVec_32 ._ID_DFR0 ∈ direct := inGroup39 (by decide)
theorem named__ID_DFR1 : .bBitVec_32 ._ID_DFR1 ∈ direct := inGroup39 (by decide)
theorem named__ID_ISAR0 : .bBitVec_32 ._ID_ISAR0 ∈ direct := inGroup39 (by decide)
theorem named__ID_ISAR1 : .bBitVec_32 ._ID_ISAR1 ∈ direct := inGroup39 (by decide)
theorem named__ID_ISAR2 : .bBitVec_32 ._ID_ISAR2 ∈ direct := inGroup39 (by decide)
theorem named__ID_ISAR3 : .bBitVec_32 ._ID_ISAR3 ∈ direct := inGroup39 (by decide)
theorem named__ID_ISAR4 : .bBitVec_32 ._ID_ISAR4 ∈ direct := inGroup39 (by decide)
theorem named__ID_ISAR5 : .bBitVec_32 ._ID_ISAR5 ∈ direct := inGroup39 (by decide)
theorem named__ID_ISAR6 : .bBitVec_32 ._ID_ISAR6 ∈ direct := inGroup39 (by decide)
theorem named__ID_MMFR0 : .bBitVec_32 ._ID_MMFR0 ∈ direct := inGroup39 (by decide)
theorem named__ID_MMFR1 : .bBitVec_32 ._ID_MMFR1 ∈ direct := inGroup39 (by decide)
theorem named__ID_MMFR2 : .bBitVec_32 ._ID_MMFR2 ∈ direct := inGroup39 (by decide)
theorem named__ID_MMFR3 : .bBitVec_32 ._ID_MMFR3 ∈ direct := inGroup39 (by decide)
theorem named__ID_MMFR4 : .bBitVec_32 ._ID_MMFR4 ∈ direct := inGroup39 (by decide)
theorem named__ID_MMFR5 : .bBitVec_32 ._ID_MMFR5 ∈ direct := inGroup39 (by decide)
theorem named__ID_PFR0 : .bBitVec_32 ._ID_PFR0 ∈ direct := inGroup39 (by decide)
theorem named__ID_PFR1 : .bBitVec_32 ._ID_PFR1 ∈ direct := inGroup39 (by decide)

private theorem inGroup40 {l : Loc} (h : l ∈ group40) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem named__ID_PFR2 : .bBitVec_32 ._ID_PFR2 ∈ direct := inGroup40 (by decide)
theorem named__IFSR_NS : .bBitVec_32 ._IFSR_NS ∈ direct := inGroup40 (by decide)
theorem named__ISR : .bBitVec_32 ._ISR ∈ direct := inGroup40 (by decide)
theorem named__MIDR : .bBitVec_32 ._MIDR ∈ direct := inGroup40 (by decide)
theorem named__MPAM1_EL1 : .bBitVec_64 ._MPAM1_EL1 ∈ direct := inGroup40 (by decide)
theorem named__MPAM3_EL3 : .bBitVec_64 ._MPAM3_EL3 ∈ direct := inGroup40 (by decide)
theorem named__MPIDR : .bBitVec_32 ._MPIDR ∈ direct := inGroup40 (by decide)
theorem named__MVFR0 : .bBitVec_32 ._MVFR0 ∈ direct := inGroup40 (by decide)
theorem named__MVFR1 : .bBitVec_32 ._MVFR1 ∈ direct := inGroup40 (by decide)
theorem named__MVFR2 : .bBitVec_32 ._MVFR2 ∈ direct := inGroup40 (by decide)
theorem named__NMRR_NS : .bBitVec_32 ._NMRR_NS ∈ direct := inGroup40 (by decide)
theorem named__PAR_EL1 : .bBitVec_128 ._PAR_EL1 ∈ direct := inGroup40 (by decide)
theorem named__PC : .field ._PC ∈ direct := inGroup40 (by decide)
theorem named__PMCCFILTR : .bBitVec_32 ._PMCCFILTR ∈ direct := inGroup40 (by decide)
theorem named__PMCNTEN : .bBitVec_64 ._PMCNTEN ∈ direct := inGroup40 (by decide)
theorem named__PMCR : .bBitVec_32 ._PMCR ∈ direct := inGroup40 (by decide)
theorem named__PMINTEN : .bBitVec_64 ._PMINTEN ∈ direct := inGroup40 (by decide)
theorem named__PMOVS : .bBitVec_64 ._PMOVS ∈ direct := inGroup40 (by decide)
theorem named__PMSELR : .bBitVec_32 ._PMSELR ∈ direct := inGroup40 (by decide)
theorem named__PMSWINC : .bBitVec_32 ._PMSWINC ∈ direct := inGroup40 (by decide)
theorem named__PMUSERENR : .bBitVec_32 ._PMUSERENR ∈ direct := inGroup40 (by decide)
theorem named__PRRR_NS : .bBitVec_32 ._PRRR_NS ∈ direct := inGroup40 (by decide)
theorem named__RMR : .bBitVec_32 ._RMR ∈ direct := inGroup40 (by decide)
theorem named__SCTLR_NS : .bBitVec_32 ._SCTLR_NS ∈ direct := inGroup40 (by decide)

private theorem inGroup41 {l : Loc} (h : l ∈ group41) : l ∈ direct :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem named__SDER : .bBitVec_32 ._SDER ∈ direct := inGroup41 (by decide)
theorem named__SDER32_EL3 : .bBitVec_64 ._SDER32_EL3 ∈ direct := inGroup41 (by decide)
theorem named__SPSR_svc : .bBitVec_32 ._SPSR_svc ∈ direct := inGroup41 (by decide)
theorem named__TRFCR : .bBitVec_32 ._TRFCR ∈ direct := inGroup41 (by decide)
theorem named__TTBCR2_NS : .bBitVec_32 ._TTBCR2_NS ∈ direct := inGroup41 (by decide)
theorem named__TTBCR_NS : .bBitVec_32 ._TTBCR_NS ∈ direct := inGroup41 (by decide)
theorem named__TTBR0_EL1 : .bBitVec_128 ._TTBR0_EL1 ∈ direct := inGroup41 (by decide)
theorem named__TTBR0_EL2 : .bBitVec_128 ._TTBR0_EL2 ∈ direct := inGroup41 (by decide)
theorem named__TTBR1_EL1 : .bBitVec_128 ._TTBR1_EL1 ∈ direct := inGroup41 (by decide)
theorem named__VBAR_NS : .bBitVec_32 ._VBAR_NS ∈ direct := inGroup41 (by decide)
theorem named__VDFSR : .bBitVec_32 ._VDFSR ∈ direct := inGroup41 (by decide)
theorem named__VDISR : .bBitVec_32 ._VDISR ∈ direct := inGroup41 (by decide)
theorem named__VMPIDR : .bBitVec_32 ._VMPIDR ∈ direct := inGroup41 (by decide)
theorem named__VPIDR : .bBitVec_32 ._VPIDR ∈ direct := inGroup41 (by decide)
theorem named__VTCR : .bBitVec_32 ._VTCR ∈ direct := inGroup41 (by decide)
theorem named__VTTBR_EL2 : .bBitVec_128 ._VTTBR_EL2 ∈ direct := inGroup41 (by decide)
theorem named__ZA : .field ._ZA ∈ direct := inGroup41 (by decide)
theorem named___CNTbase_frequency : .bBitVec_32 .__CNTbase_frequency ∈ direct :=
  inGroup41 (by decide)
theorem named___block_bbm_implemented : .bInt .__block_bbm_implemented ∈ direct :=
  inGroup41 (by decide)
theorem named___dczid_log2_block_size : .bInt .__dczid_log2_block_size ∈ direct :=
  inGroup41 (by decide)
theorem named___empam_force_ns_implemented : .bBool .__empam_force_ns_implemented ∈ direct :=
  inGroup41 (by decide)
theorem named___empam_sdeflt_implemented : .bBool .__empam_sdeflt_implemented ∈ direct :=
  inGroup41 (by decide)
theorem named___empam_tidr_implemented : .bBool .__empam_tidr_implemented ∈ direct :=
  inGroup41 (by decide)
theorem named___exclusive_granule_size : .bBitVec_4 .__exclusive_granule_size ∈ direct :=
  inGroup41 (by decide)

private theorem inGroup42 {l : Loc} (h : l ∈ group42) : l ∈ direct :=
  List.mem_append_left _ (List.mem_append_right _ h)
theorem named___feat_rpres : .bBool .__feat_rpres ∈ direct := inGroup42 (by decide)
theorem named___g1_activity_monitor_implemented : .bBitVec_16 .__g1_activity_monitor_implemented ∈
    direct :=
  inGroup42 (by decide)
theorem named___g1_activity_monitor_offset_implemented : .bBitVec_16
    .__g1_activity_monitor_offset_implemented ∈ direct :=
  inGroup42 (by decide)
theorem named___gmid_log2_block_size : .bInt .__gmid_log2_block_size ∈ direct :=
  inGroup42 (by decide)
theorem named___ignore_rvbar_in_aarch32 : .bBool .__ignore_rvbar_in_aarch32 ∈ direct :=
  inGroup42 (by decide)
theorem named___max_implemented_smeveclen : .bInt .__max_implemented_smeveclen ∈ direct :=
  inGroup42 (by decide)
theorem named___max_implemented_sveveclen : .bInt .__max_implemented_sveveclen ∈ direct :=
  inGroup42 (by decide)
theorem named___mecid_width : .bBitVec_4 .__mecid_width ∈ direct := inGroup42 (by decide)
theorem named___mpam_frac : .bBitVec_4 .__mpam_frac ∈ direct := inGroup42 (by decide)
theorem named___mpam_has_altsp : .bBool .__mpam_has_altsp ∈ direct := inGroup42 (by decide)
theorem named___mpam_has_hcr : .bBool .__mpam_has_hcr ∈ direct := inGroup42 (by decide)
theorem named___mpam_major : .bBitVec_4 .__mpam_major ∈ direct := inGroup42 (by decide)
theorem named___mpam_partid_max : .bBitVec_16 .__mpam_partid_max ∈ direct := inGroup42 (by decide)
theorem named___mpam_pmg_max : .bBitVec_8 .__mpam_pmg_max ∈ direct := inGroup42 (by decide)
theorem named___mpam_vpmr_max : .field .__mpam_vpmr_max ∈ direct := inGroup42 (by decide)
theorem named___num_ctx_breakpoints : .bInt .__num_ctx_breakpoints ∈ direct := inGroup42 (by decide)
theorem named___rme_l0gptsz : .bBitVec_4 .__rme_l0gptsz ∈ direct := inGroup42 (by decide)
theorem named___supported_pa_size : .bInt .__supported_pa_size ∈ direct := inGroup42 (by decide)
theorem named___supported_va_size : .bInt .__supported_va_size ∈ direct := inGroup42 (by decide)
theorem named___trcclaim_tags : .bBitVec_32 .__trcclaim_tags ∈ direct := inGroup42 (by decide)
theorem named_v8Ap0_IMPLEMENTED : .bBool .v8Ap0_IMPLEMENTED ∈ direct := inGroup42 (by decide)
theorem named_v8Ap1_IMPLEMENTED : .bBool .v8Ap1_IMPLEMENTED ∈ direct := inGroup42 (by decide)
theorem named_v8Ap2_IMPLEMENTED : .bBool .v8Ap2_IMPLEMENTED ∈ direct := inGroup42 (by decide)
theorem named_v8Ap3_IMPLEMENTED : .bBool .v8Ap3_IMPLEMENTED ∈ direct := inGroup42 (by decide)

private theorem inGroup43 {l : Loc} (h : l ∈ group43) : l ∈ direct := List.mem_append_right _ h
theorem named_v8Ap4_IMPLEMENTED : .bBool .v8Ap4_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v8Ap5_IMPLEMENTED : .bBool .v8Ap5_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v8Ap6_IMPLEMENTED : .bBool .v8Ap6_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v8Ap7_IMPLEMENTED : .bBool .v8Ap7_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v8Ap8_IMPLEMENTED : .bBool .v8Ap8_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v8Ap9_IMPLEMENTED : .bBool .v8Ap9_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v9Ap0_IMPLEMENTED : .bBool .v9Ap0_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v9Ap1_IMPLEMENTED : .bBool .v9Ap1_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v9Ap2_IMPLEMENTED : .bBool .v9Ap2_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v9Ap3_IMPLEMENTED : .bBool .v9Ap3_IMPLEMENTED ∈ direct := inGroup43 (by decide)
theorem named_v9Ap4_IMPLEMENTED : .bBool .v9Ap4_IMPLEMENTED ∈ direct := inGroup43 (by decide)

elab "system_write_member" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some loc := target.getAppArgs.find? (fun x =>
      x.getAppNumArgs == 1 && x.getAppFn.constName?.any (fun n => (`IsaWitness.Std.Loc).isPrefixOf
                                                         n)) |
    throwError "No literal typed location"
  let some key := loc.getAppArgs.back?.bind Expr.constName? | throwError "No literal register key"
  let lemma := Name.str `IsaWitness.Std.UserView.ConcreteSystemWriteScope
      ("named_" ++ key.getString!)
  unless (← getEnv).contains lemma do throwError "Register key is outside this direct scope: {key}"
  let proof ← mkAppM ``ConcreteSystemAgreement.directIn #[mkConst lemma]
  goal.assign proof

end
end IsaWitness.Std.UserView.ConcreteSystemWriteScope
