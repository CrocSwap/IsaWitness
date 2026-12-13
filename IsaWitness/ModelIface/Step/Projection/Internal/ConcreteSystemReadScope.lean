/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAgreement
public import IsaWitness.ModelIface.Step.ConcreteSystemReadScopeDefs
import IsaWitness.ModelIface.Step.ConcreteSystemReadScopeDefs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemReadScope
open IsaWitness.Std IsaWitness.Std.UserView
open Lean Elab Tactic Meta
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
@[expose] public section

def group3 : List Loc :=
  [.bBitVec_64 .CNTHVS_CVAL_EL2,
   .bBitVec_64 .CNTHV_CTL_EL2,
   .bBitVec_64 .CNTHV_CVAL_EL2,
   .bBitVec_64 .CNTKCTL_EL1,
   .bBitVec_64 .CNTPOFF_EL2,
   .bBitVec_64 .CNTPS_CTL_EL1,
   .bBitVec_64 .CNTPS_CVAL_EL1,
   .bBitVec_64 .CNTP_CTL_EL0,
   .bBitVec_64 .CNTP_CVAL_EL0,
   .bBitVec_64 .CNTVOFF_EL2,
   .bBitVec_64 .CNTV_CTL_EL0,
   .bBitVec_64 .CNTV_CVAL_EL0,
   .bBitVec_64 .CONTEXTIDR_EL1,
   .bBitVec_64 .CONTEXTIDR_EL2,
   .bBitVec_64 .CPACR_EL1,
   .bBitVec_64 .CPTR_EL2,
   .bBitVec_64 .CPTR_EL3,
   .bBitVec_64 .CSSELR_EL1,
   .bBitVec_64 .CTR_EL0,
   .bBitVec_64 .DACR32_EL2,
   .bBitVec_64 .DBGAUTHSTATUS_EL1,
   .bVector_BitVec_64_64 .DBGBCR_EL1,
   .bVector_BitVec_64_64 .DBGBVR_EL1,
   .bBitVec_64 .DBGCLAIMCLR_EL1]

def group4 : List Loc :=
  [.bBitVec_64 .DBGCLAIMSET_EL1,
   .bBitVec_64 .DBGDTRRX_EL0,
   .bBitVec_64 .DBGDTRTX_EL0,
   .bBitVec_64 .DBGPRCR_EL1,
   .bBitVec_64 .DBGVCR32_EL2,
   .bVector_BitVec_64_64 .DBGWCR_EL1,
   .bVector_BitVec_64_64 .DBGWVR_EL1,
   .bBitVec_64 .DCZID_EL0,
   .bBitVec_64 .DISR_EL1,
   .bBitVec_64 .DLR_EL0,
   .bBitVec_64 .DSPSR_EL0,
   .bBitVec_64 .ELR_EL1,
   .bBitVec_64 .ELR_EL2,
   .bBitVec_64 .ELR_EL3,
   .bBitVec_64 .ERRIDR_EL1,
   .bBitVec_64 .ERRSELR_EL1,
   .bVector_BitVec_64_4 .ERRnFR,
   .bBitVec_64 .ERXADDR_EL1,
   .bBitVec_64 .ERXCTLR_EL1,
   .bBitVec_64 .ERXFR_EL1,
   .bBitVec_64 .ERXGSR_EL1,
   .bBitVec_64 .ERXMISC0_EL1,
   .bBitVec_64 .ERXMISC1_EL1,
   .bBitVec_64 .ERXMISC2_EL1]

def group6 : List Loc :=
  [.bBitVec_64 .GPCCR_EL3,
   .bBitVec_64 .GPTBR_EL3,
   .bBitVec_64 .HACR_EL2,
   .bBitVec_64 .HAFGRTR_EL2,
   .bBitVec_64 .HCRX_EL2,
   .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .HDFGRTR2_EL2,
   .bBitVec_64 .HDFGRTR_EL2,
   .bBitVec_64 .HDFGWTR2_EL2,
   .bBitVec_64 .HDFGWTR_EL2,
   .bBitVec_64 .HFGITR2_EL2,
   .bBitVec_64 .HFGITR_EL2,
   .bBitVec_64 .HFGRTR2_EL2,
   .bBitVec_64 .HFGRTR_EL2,
   .bBitVec_64 .HFGWTR2_EL2,
   .bBitVec_64 .HFGWTR_EL2,
   .bBitVec_64 .HPFAR_EL2,
   .bBitVec_64 .HSTR_EL2,
   .bVector_BitVec_64_4 .ICC_AP0R_EL1,
   .bVector_BitVec_64_4 .ICC_AP1R_EL1_NS,
   .bVector_BitVec_64_4 .ICC_AP1R_EL1_S,
   .bBitVec_64 .ICC_BPR0_EL1,
   .bBitVec_64 .ICC_BPR1_EL1_NS,
   .bBitVec_64 .ICC_BPR1_EL1_S]

def group10 : List Loc :=
  [.bBitVec_64 .ID_MMFR4_EL1,
   .bBitVec_64 .ID_MMFR5_EL1,
   .bBitVec_64 .ID_PFR0_EL1,
   .bBitVec_64 .ID_PFR1_EL1,
   .bBitVec_64 .ID_PFR2_EL1,
   .bBitVec_64 .IFSR32_EL2,
   .bBitVec_64 .ISR_EL1,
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
   .bBitVec_64 .MDCCINT_EL1,
   .bBitVec_64 .MDCCSR_EL0,
   .bBitVec_64 .MDCR_EL2,
   .bBitVec_64 .MDCR_EL3,
   .bBitVec_64 .MDRAR_EL1,
   .bBitVec_64 .MDSCR_EL1]

def group11 : List Loc :=
  [.bBitVec_64 .MDSELR_EL1,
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
   .bBitVec_64 .MPAMVPM0_EL2,
   .bBitVec_64 .MPAMVPM1_EL2,
   .bBitVec_64 .MPAMVPM2_EL2,
   .bBitVec_64 .MPAMVPM3_EL2,
   .bBitVec_64 .MPAMVPM4_EL2,
   .bBitVec_64 .MPAMVPM5_EL2,
   .bBitVec_64 .MPAMVPM6_EL2,
   .bBitVec_64 .MPAMVPM7_EL2,
   .bBitVec_64 .MPAMVPMV_EL2,
   .bBitVec_64 .MPIDR_EL1]

def group12 : List Loc :=
  [.bBitVec_64 .MVFR0_EL1,
   .bBitVec_64 .MVFR1_EL1,
   .bBitVec_64 .MVFR2_EL1,
   .bInt .NUM_BREAKPOINTS,
   .bInt .NUM_WATCHPOINTS,
   .bBitVec_64 .OSDLR_EL1,
   .bBitVec_64 .OSDTRRX_EL1,
   .bBitVec_64 .OSDTRTX_EL1,
   .bBitVec_64 .OSECCR_EL1,
   .bBitVec_64 .OSLSR_EL1,
   .bBitVec_64 .PAR_NS,
   .bBitVec_64 .PAR_S,
   .bBitVec_64 .PFAR_EL1,
   .bBitVec_64 .PFAR_EL2,
   .bBitVec_64 .PIRE0_EL1,
   .bBitVec_64 .PIRE0_EL2,
   .bBitVec_64 .PIR_EL1,
   .bBitVec_64 .PIR_EL2,
   .bBitVec_64 .PIR_EL3,
   .bBitVec_64 .PMBIDR_EL1,
   .bBitVec_64 .PMBLIMITR_EL1,
   .bBitVec_64 .PMBPTR_EL1,
   .bBitVec_64 .PMBSR_EL1,
   .bBitVec_64 .PMCCFILTR_EL0]

def group14 : List Loc :=
  [.bBitVec_64 .PMSEVFR_EL1,
   .bBitVec_64 .PMSFCR_EL1,
   .bBitVec_64 .PMSICR_EL1,
   .bBitVec_64 .PMSIDR_EL1,
   .bBitVec_64 .PMSIRR_EL1,
   .bBitVec_64 .PMSLATFR_EL1,
   .bBitVec_64 .PMSNEVFR_EL1,
   .bBitVec_64 .PMSSCR_EL1,
   .bBitVec_64 .PMUACR_EL1,
   .bBitVec_64 .PMUSERENR_EL0,
   .bBitVec_64 .POR_EL0,
   .bBitVec_64 .POR_EL1,
   .bBitVec_64 .POR_EL2,
   .bBitVec_64 .POR_EL3,
   .field .PhysicalCount,
   .bBitVec_128 .RCWMASK_EL1,
   .bBitVec_128 .RCWSMASK_EL1,
   .bBitVec_64 .REVIDR_EL1,
   .bBitVec_64 .RGSR_EL1,
   .bBitVec_64 .RMR_EL1,
   .bBitVec_64 .RMR_EL2,
   .bBitVec_64 .RMR_EL3,
   .bBitVec_64 .RNDR,
   .bBitVec_64 .RNDRRS]

def group15 : List Loc :=
  [.bBitVec_64 .RVBAR_EL1,
   .bBitVec_64 .RVBAR_EL2,
   .bBitVec_64 .RVBAR_EL3,
   .bVector_BitVec_64_64 .Records_INF,
   .bVector_BitVec_64_64 .Records_SRC,
   .bVector_BitVec_64_64 .Records_TGT,
   .bBitVec_64 .S2PIR_EL2,
   .bBitVec_64 .S2POR_EL1,
   .bBitVec_64 .SCR_EL3,
   .bBitVec_64 .SCTLR2_EL1,
   .bBitVec_64 .SCTLR2_EL2,
   .bBitVec_64 .SCTLR2_EL3,
   .bBitVec_64 .SCTLR_EL1,
   .bBitVec_64 .SCTLR_EL2,
   .bBitVec_64 .SCTLR_EL3,
   .bBitVec_64 .SCXTNUM_EL0,
   .bBitVec_64 .SCXTNUM_EL1,
   .bBitVec_64 .SCXTNUM_EL2,
   .bBitVec_64 .SCXTNUM_EL3,
   .bBitVec_64 .SDER32_EL2,
   .bBitVec_64 .SMCR_EL1,
   .bBitVec_64 .SMCR_EL2,
   .bBitVec_64 .SMCR_EL3,
   .bBitVec_64 .SMIDR_EL1]

def group16 : List Loc :=
  [.bBitVec_64 .SMPRIMAP_EL2,
   .bBitVec_64 .SMPRI_EL1,
   .bBitVec_64 .SPMACCESSR_EL1,
   .bBitVec_64 .SPMACCESSR_EL2,
   .bBitVec_64 .SPMACCESSR_EL3,
   .bBitVec_64 .SPMSELR_EL0,
   .bBitVec_64 .SPSR_EL1,
   .bBitVec_64 .SPSR_EL2,
   .bBitVec_64 .SPSR_EL3,
   .bBitVec_64 .SPSR_abt,
   .bBitVec_64 .SPSR_fiq,
   .bBitVec_64 .SPSR_irq,
   .bBitVec_64 .SPSR_und,
   .field .SP_EL0,
   .field .SP_EL1,
   .field .SP_EL2,
   .bBitVec_64 .TCR2_EL1,
   .bBitVec_64 .TCR2_EL2,
   .bBitVec_64 .TCR_EL1,
   .bBitVec_64 .TCR_EL2,
   .bBitVec_64 .TCR_EL3,
   .bBitVec_64 .TFSRE0_EL1,
   .bBitVec_64 .TFSR_EL1,
   .bBitVec_64 .TFSR_EL2]

def group17 : List Loc :=
  [.bBitVec_64 .TFSR_EL3,
   .bBitVec_64 .TPIDR2_EL0,
   .bBitVec_64 .TPIDRRO_EL0,
   .bBitVec_64 .TPIDR_EL0,
   .bBitVec_64 .TPIDR_EL1,
   .bBitVec_64 .TPIDR_EL2,
   .bBitVec_64 .TPIDR_EL3,
   .bBitVec_64 .TRFCR_EL1,
   .bBitVec_64 .TRFCR_EL2,
   .field .TSTATE,
   .bBitVec_64 .TTBR0_EL3,
   .bBitVec_128 .TTBR1_EL2,
   .bBitVec_64 .VBAR_EL1,
   .bBitVec_64 .VBAR_EL2,
   .bBitVec_64 .VBAR_EL3,
   .bBitVec_64 .VDISR_EL2,
   .bBitVec_64 .VMECID_A_EL2,
   .bBitVec_64 .VMECID_P_EL2,
   .bBitVec_64 .VMPIDR_EL2,
   .bBitVec_64 .VNCR_EL2,
   .bBitVec_64 .VPIDR_EL2,
   .bBitVec_64 .VSESR_EL2,
   .bBitVec_64 .VSTCR_EL2,
   .bBitVec_64 .VSTTBR_EL2]

def group18 : List Loc :=
  [.bBitVec_64 .VTCR_EL2,
   .bBitVec_64 .ZCR_EL1,
   .bBitVec_64 .ZCR_EL2,
   .bBitVec_64 .ZCR_EL3,
   .bVector_BitVec_64_4 ._AMEVCNTR0_EL0,
   .bBitVec_64 ._CNTVOFF,
   .bBitVec_64 ._DBGDTR_EL0,
   .bBitVec_64 ._MPAM1_EL1,
   .bBitVec_64 ._MPAM3_EL3,
   .bBitVec_128 ._PAR_EL1,
   .bVector_BitVec_64_7 .__DCACHE_CCSIDR_RESET,
   .bOption_InterruptID .__GIC_Pending,
   .bVector_BitVec_64_7 .__ICACHE_CCSIDR_RESET,
   .bBitVec_16 .__g1_activity_monitor_implemented,
   .bBitVec_16 .__g1_activity_monitor_offset_implemented,
   .bBitVec_32 .__trcclaim_tags]

@[expose] def direct : List Loc :=
  group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9
      ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++
          group18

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
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (h))))))))))))))))))
theorem named_ACCDATA_EL1 : .bBitVec_64 .ACCDATA_EL1 ∈ direct := inGroup0 (by decide)
theorem named_ACTLR_EL1 : .bBitVec_64 .ACTLR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_ACTLR_EL2 : .bBitVec_64 .ACTLR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_ACTLR_EL3 : .bBitVec_64 .ACTLR_EL3 ∈ direct := inGroup0 (by decide)
theorem named_AFSR0_EL1 : .bBitVec_64 .AFSR0_EL1 ∈ direct := inGroup0 (by decide)
theorem named_AFSR0_EL2 : .bBitVec_64 .AFSR0_EL2 ∈ direct := inGroup0 (by decide)
theorem named_AFSR0_EL3 : .bBitVec_64 .AFSR0_EL3 ∈ direct := inGroup0 (by decide)
theorem named_AFSR1_EL1 : .bBitVec_64 .AFSR1_EL1 ∈ direct := inGroup0 (by decide)
theorem named_AFSR1_EL2 : .bBitVec_64 .AFSR1_EL2 ∈ direct := inGroup0 (by decide)
theorem named_AFSR1_EL3 : .bBitVec_64 .AFSR1_EL3 ∈ direct := inGroup0 (by decide)
theorem named_AIDR_EL1 : .bBitVec_64 .AIDR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_AMAIR2_EL1 : .bBitVec_64 .AMAIR2_EL1 ∈ direct := inGroup0 (by decide)
theorem named_AMAIR2_EL2 : .bBitVec_64 .AMAIR2_EL2 ∈ direct := inGroup0 (by decide)
theorem named_AMAIR2_EL3 : .bBitVec_64 .AMAIR2_EL3 ∈ direct := inGroup0 (by decide)
theorem named_AMAIR_EL1 : .bBitVec_64 .AMAIR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_AMAIR_EL2 : .bBitVec_64 .AMAIR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_AMAIR_EL3 : .bBitVec_64 .AMAIR_EL3 ∈ direct := inGroup0 (by decide)
theorem named_AMCFGR_EL0 : .bBitVec_64 .AMCFGR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCG1IDR_EL0 : .bBitVec_64 .AMCG1IDR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCGCR_EL0 : .bBitVec_64 .AMCGCR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCNTENCLR0_EL0 : .bBitVec_64 .AMCNTENCLR0_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCNTENCLR1_EL0 : .bBitVec_64 .AMCNTENCLR1_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCNTENSET0_EL0 : .bBitVec_64 .AMCNTENSET0_EL0 ∈ direct := inGroup0 (by decide)
theorem named_AMCNTENSET1_EL0 : .bBitVec_64 .AMCNTENSET1_EL0 ∈ direct := inGroup0 (by decide)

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
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))
theorem named_AMCR_EL0 : .bBitVec_64 .AMCR_EL0 ∈ direct := inGroup1 (by decide)
theorem named_AMEVCNTR0 : .bVector_BitVec_64_4 .AMEVCNTR0 ∈ direct := inGroup1 (by decide)
theorem named_AMEVCNTR1_EL0 : .bVector_BitVec_64_16 .AMEVCNTR1_EL0 ∈ direct := inGroup1 (by decide)
theorem named_AMEVCNTVOFF0_EL2 : .bVector_BitVec_64_16 .AMEVCNTVOFF0_EL2 ∈ direct :=
  inGroup1 (by decide)
theorem named_AMEVCNTVOFF1_EL2 : .bVector_BitVec_64_16 .AMEVCNTVOFF1_EL2 ∈ direct :=
  inGroup1 (by decide)
theorem named_AMEVTYPER0_EL0 : .bVector_BitVec_64_4 .AMEVTYPER0_EL0 ∈ direct := inGroup1 (by decide)
theorem named_AMEVTYPER1_EL0 : .bVector_BitVec_64_16 .AMEVTYPER1_EL0 ∈ direct :=
  inGroup1 (by decide)
theorem named_AMUSERENR_EL0 : .bBitVec_64 .AMUSERENR_EL0 ∈ direct := inGroup1 (by decide)
theorem named_APDAKeyHi_EL1 : .bBitVec_64 .APDAKeyHi_EL1 ∈ direct := inGroup1 (by decide)
theorem named_APDAKeyLo_EL1 : .bBitVec_64 .APDAKeyLo_EL1 ∈ direct := inGroup1 (by decide)
theorem named_APDBKeyHi_EL1 : .bBitVec_64 .APDBKeyHi_EL1 ∈ direct := inGroup1 (by decide)
theorem named_APDBKeyLo_EL1 : .bBitVec_64 .APDBKeyLo_EL1 ∈ direct := inGroup1 (by decide)
theorem named_APGAKeyHi_EL1 : .bBitVec_64 .APGAKeyHi_EL1 ∈ direct := inGroup1 (by decide)
theorem named_APGAKeyLo_EL1 : .bBitVec_64 .APGAKeyLo_EL1 ∈ direct := inGroup1 (by decide)
theorem named_APIAKeyHi_EL1 : .bBitVec_64 .APIAKeyHi_EL1 ∈ direct := inGroup1 (by decide)
theorem named_APIAKeyLo_EL1 : .bBitVec_64 .APIAKeyLo_EL1 ∈ direct := inGroup1 (by decide)
theorem named_APIBKeyHi_EL1 : .bBitVec_64 .APIBKeyHi_EL1 ∈ direct := inGroup1 (by decide)
theorem named_APIBKeyLo_EL1 : .bBitVec_64 .APIBKeyLo_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBCR_EL1 : .bBitVec_64 .BRBCR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBCR_EL2 : .bBitVec_64 .BRBCR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_BRBFCR_EL1 : .bBitVec_64 .BRBFCR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBIDR0_EL1 : .bBitVec_64 .BRBIDR0_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBINFINJ_EL1 : .bBitVec_64 .BRBINFINJ_EL1 ∈ direct := inGroup1 (by decide)
theorem named_BRBINF_EL1 : .bVector_BitVec_64_32 .BRBINF_EL1 ∈ direct := inGroup1 (by decide)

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
                 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))
theorem named_BRBSRCINJ_EL1 : .bBitVec_64 .BRBSRCINJ_EL1 ∈ direct := inGroup2 (by decide)
theorem named_BRBSRC_EL1 : .bVector_BitVec_64_32 .BRBSRC_EL1 ∈ direct := inGroup2 (by decide)
theorem named_BRBTGTINJ_EL1 : .bBitVec_64 .BRBTGTINJ_EL1 ∈ direct := inGroup2 (by decide)
theorem named_BRBTGT_EL1 : .bVector_BitVec_64_32 .BRBTGT_EL1 ∈ direct := inGroup2 (by decide)
theorem named_BRBTS_EL1 : .bBitVec_64 .BRBTS_EL1 ∈ direct := inGroup2 (by decide)
theorem named_C40_IMPDEF_BOOL_0 : .bBool .C40_IMPDEF_BOOL_0 ∈ direct := inGroup2 (by decide)
theorem named_C40_IMPDEF_BOOL_1 : .bBool .C40_IMPDEF_BOOL_1 ∈ direct := inGroup2 (by decide)
theorem named_C40_IMPDEF_BOOL_11 : .bBool .C40_IMPDEF_BOOL_11 ∈ direct := inGroup2 (by decide)
theorem named_C40_IMPDEF_BOOL_2 : .bBool .C40_IMPDEF_BOOL_2 ∈ direct := inGroup2 (by decide)
theorem named_C40_IMPDEF_BOOL_3 : .bBool .C40_IMPDEF_BOOL_3 ∈ direct := inGroup2 (by decide)
theorem named_C40_IMPDEF_BOOL_4 : .bBool .C40_IMPDEF_BOOL_4 ∈ direct := inGroup2 (by decide)
theorem named_C40_IMPDEF_BOOL_5 : .bBool .C40_IMPDEF_BOOL_5 ∈ direct := inGroup2 (by decide)
theorem named_C40_IMPDEF_BOOL_6 : .bBool .C40_IMPDEF_BOOL_6 ∈ direct := inGroup2 (by decide)
theorem named_C40_IMPDEF_BOOL_9 : .bBool .C40_IMPDEF_BOOL_9 ∈ direct := inGroup2 (by decide)
theorem named_CCSIDR2_EL1 : .bBitVec_64 .CCSIDR2_EL1 ∈ direct := inGroup2 (by decide)
theorem named_CCSIDR_EL1 : .bBitVec_64 .CCSIDR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_CLIDR_EL1 : .bBitVec_64 .CLIDR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_CNTFRQ_EL0 : .bBitVec_64 .CNTFRQ_EL0 ∈ direct := inGroup2 (by decide)
theorem named_CNTHCTL_EL2 : .bBitVec_64 .CNTHCTL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHPS_CTL_EL2 : .bBitVec_64 .CNTHPS_CTL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHPS_CVAL_EL2 : .bBitVec_64 .CNTHPS_CVAL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHP_CTL_EL2 : .bBitVec_64 .CNTHP_CTL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHP_CVAL_EL2 : .bBitVec_64 .CNTHP_CVAL_EL2 ∈ direct := inGroup2 (by decide)
theorem named_CNTHVS_CTL_EL2 : .bBitVec_64 .CNTHVS_CTL_EL2 ∈ direct := inGroup2 (by decide)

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
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))
theorem named_CNTHVS_CVAL_EL2 : .bBitVec_64 .CNTHVS_CVAL_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CNTHV_CTL_EL2 : .bBitVec_64 .CNTHV_CTL_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CNTHV_CVAL_EL2 : .bBitVec_64 .CNTHV_CVAL_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CNTKCTL_EL1 : .bBitVec_64 .CNTKCTL_EL1 ∈ direct := inGroup3 (by decide)
theorem named_CNTPOFF_EL2 : .bBitVec_64 .CNTPOFF_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CNTPS_CTL_EL1 : .bBitVec_64 .CNTPS_CTL_EL1 ∈ direct := inGroup3 (by decide)
theorem named_CNTPS_CVAL_EL1 : .bBitVec_64 .CNTPS_CVAL_EL1 ∈ direct := inGroup3 (by decide)
theorem named_CNTP_CTL_EL0 : .bBitVec_64 .CNTP_CTL_EL0 ∈ direct := inGroup3 (by decide)
theorem named_CNTP_CVAL_EL0 : .bBitVec_64 .CNTP_CVAL_EL0 ∈ direct := inGroup3 (by decide)
theorem named_CNTVOFF_EL2 : .bBitVec_64 .CNTVOFF_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CNTV_CTL_EL0 : .bBitVec_64 .CNTV_CTL_EL0 ∈ direct := inGroup3 (by decide)
theorem named_CNTV_CVAL_EL0 : .bBitVec_64 .CNTV_CVAL_EL0 ∈ direct := inGroup3 (by decide)
theorem named_CONTEXTIDR_EL1 : .bBitVec_64 .CONTEXTIDR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_CONTEXTIDR_EL2 : .bBitVec_64 .CONTEXTIDR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CPACR_EL1 : .bBitVec_64 .CPACR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_CPTR_EL2 : .bBitVec_64 .CPTR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_CPTR_EL3 : .bBitVec_64 .CPTR_EL3 ∈ direct := inGroup3 (by decide)
theorem named_CSSELR_EL1 : .bBitVec_64 .CSSELR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_CTR_EL0 : .bBitVec_64 .CTR_EL0 ∈ direct := inGroup3 (by decide)
theorem named_DACR32_EL2 : .bBitVec_64 .DACR32_EL2 ∈ direct := inGroup3 (by decide)
theorem named_DBGAUTHSTATUS_EL1 : .bBitVec_64 .DBGAUTHSTATUS_EL1 ∈ direct := inGroup3 (by decide)
theorem named_DBGBCR_EL1 : .bVector_BitVec_64_64 .DBGBCR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_DBGBVR_EL1 : .bVector_BitVec_64_64 .DBGBVR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_DBGCLAIMCLR_EL1 : .bBitVec_64 .DBGCLAIMCLR_EL1 ∈ direct := inGroup3 (by decide)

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
               (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))
theorem named_DBGCLAIMSET_EL1 : .bBitVec_64 .DBGCLAIMSET_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DBGDTRRX_EL0 : .bBitVec_64 .DBGDTRRX_EL0 ∈ direct := inGroup4 (by decide)
theorem named_DBGDTRTX_EL0 : .bBitVec_64 .DBGDTRTX_EL0 ∈ direct := inGroup4 (by decide)
theorem named_DBGPRCR_EL1 : .bBitVec_64 .DBGPRCR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DBGVCR32_EL2 : .bBitVec_64 .DBGVCR32_EL2 ∈ direct := inGroup4 (by decide)
theorem named_DBGWCR_EL1 : .bVector_BitVec_64_64 .DBGWCR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DBGWVR_EL1 : .bVector_BitVec_64_64 .DBGWVR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DCZID_EL0 : .bBitVec_64 .DCZID_EL0 ∈ direct := inGroup4 (by decide)
theorem named_DISR_EL1 : .bBitVec_64 .DISR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_DLR_EL0 : .bBitVec_64 .DLR_EL0 ∈ direct := inGroup4 (by decide)
theorem named_DSPSR_EL0 : .bBitVec_64 .DSPSR_EL0 ∈ direct := inGroup4 (by decide)
theorem named_ELR_EL1 : .bBitVec_64 .ELR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_ELR_EL2 : .bBitVec_64 .ELR_EL2 ∈ direct := inGroup4 (by decide)
theorem named_ELR_EL3 : .bBitVec_64 .ELR_EL3 ∈ direct := inGroup4 (by decide)
theorem named_ERRIDR_EL1 : .bBitVec_64 .ERRIDR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_ERRSELR_EL1 : .bBitVec_64 .ERRSELR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_ERRnFR : .bVector_BitVec_64_4 .ERRnFR ∈ direct := inGroup4 (by decide)
theorem named_ERXADDR_EL1 : .bBitVec_64 .ERXADDR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_ERXCTLR_EL1 : .bBitVec_64 .ERXCTLR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_ERXFR_EL1 : .bBitVec_64 .ERXFR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_ERXGSR_EL1 : .bBitVec_64 .ERXGSR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_ERXMISC0_EL1 : .bBitVec_64 .ERXMISC0_EL1 ∈ direct := inGroup4 (by decide)
theorem named_ERXMISC1_EL1 : .bBitVec_64 .ERXMISC1_EL1 ∈ direct := inGroup4 (by decide)
theorem named_ERXMISC2_EL1 : .bBitVec_64 .ERXMISC2_EL1 ∈ direct := inGroup4 (by decide)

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
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))
theorem named_ERXMISC3_EL1 : .bBitVec_64 .ERXMISC3_EL1 ∈ direct := inGroup5 (by decide)
theorem named_ERXPFGCDN_EL1 : .bBitVec_64 .ERXPFGCDN_EL1 ∈ direct := inGroup5 (by decide)
theorem named_ERXPFGCTL_EL1 : .bBitVec_64 .ERXPFGCTL_EL1 ∈ direct := inGroup5 (by decide)
theorem named_ERXPFGF_EL1 : .bBitVec_64 .ERXPFGF_EL1 ∈ direct := inGroup5 (by decide)
theorem named_ERXSTATUS_EL1 : .bBitVec_64 .ERXSTATUS_EL1 ∈ direct := inGroup5 (by decide)
theorem named_ESR_EL1 : .bBitVec_64 .ESR_EL1 ∈ direct := inGroup5 (by decide)
theorem named_ESR_EL2 : .bBitVec_64 .ESR_EL2 ∈ direct := inGroup5 (by decide)
theorem named_ESR_EL3 : .bBitVec_64 .ESR_EL3 ∈ direct := inGroup5 (by decide)
theorem named_FAR_EL1 : .bBitVec_64 .FAR_EL1 ∈ direct := inGroup5 (by decide)
theorem named_FAR_EL2 : .bBitVec_64 .FAR_EL2 ∈ direct := inGroup5 (by decide)
theorem named_FAR_EL3 : .bBitVec_64 .FAR_EL3 ∈ direct := inGroup5 (by decide)
theorem named_FPCR : .field .FPCR ∈ direct := inGroup5 (by decide)
theorem named_FPEXC32_EL2 : .bBitVec_64 .FPEXC32_EL2 ∈ direct := inGroup5 (by decide)
theorem named_FPSR : .field .FPSR ∈ direct := inGroup5 (by decide)
theorem named_GCR_EL1 : .bBitVec_64 .GCR_EL1 ∈ direct := inGroup5 (by decide)
theorem named_GCSCRE0_EL1 : .bBitVec_64 .GCSCRE0_EL1 ∈ direct := inGroup5 (by decide)
theorem named_GCSCR_EL1 : .bBitVec_64 .GCSCR_EL1 ∈ direct := inGroup5 (by decide)
theorem named_GCSCR_EL2 : .bBitVec_64 .GCSCR_EL2 ∈ direct := inGroup5 (by decide)
theorem named_GCSCR_EL3 : .bBitVec_64 .GCSCR_EL3 ∈ direct := inGroup5 (by decide)
theorem named_GCSPR_EL0 : .bBitVec_64 .GCSPR_EL0 ∈ direct := inGroup5 (by decide)
theorem named_GCSPR_EL1 : .bBitVec_64 .GCSPR_EL1 ∈ direct := inGroup5 (by decide)
theorem named_GCSPR_EL2 : .bBitVec_64 .GCSPR_EL2 ∈ direct := inGroup5 (by decide)
theorem named_GCSPR_EL3 : .bBitVec_64 .GCSPR_EL3 ∈ direct := inGroup5 (by decide)
theorem named_GMID_EL1 : .bBitVec_64 .GMID_EL1 ∈ direct := inGroup5 (by decide)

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
             (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))
theorem named_GPCCR_EL3 : .bBitVec_64 .GPCCR_EL3 ∈ direct := inGroup6 (by decide)
theorem named_GPTBR_EL3 : .bBitVec_64 .GPTBR_EL3 ∈ direct := inGroup6 (by decide)
theorem named_HACR_EL2 : .bBitVec_64 .HACR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HAFGRTR_EL2 : .bBitVec_64 .HAFGRTR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HCRX_EL2 : .bBitVec_64 .HCRX_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HCR_EL2 : .bBitVec_64 .HCR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HDFGRTR2_EL2 : .bBitVec_64 .HDFGRTR2_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HDFGRTR_EL2 : .bBitVec_64 .HDFGRTR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HDFGWTR2_EL2 : .bBitVec_64 .HDFGWTR2_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HDFGWTR_EL2 : .bBitVec_64 .HDFGWTR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HFGITR2_EL2 : .bBitVec_64 .HFGITR2_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HFGITR_EL2 : .bBitVec_64 .HFGITR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HFGRTR2_EL2 : .bBitVec_64 .HFGRTR2_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HFGRTR_EL2 : .bBitVec_64 .HFGRTR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HFGWTR2_EL2 : .bBitVec_64 .HFGWTR2_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HFGWTR_EL2 : .bBitVec_64 .HFGWTR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HPFAR_EL2 : .bBitVec_64 .HPFAR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_HSTR_EL2 : .bBitVec_64 .HSTR_EL2 ∈ direct := inGroup6 (by decide)
theorem named_ICC_AP0R_EL1 : .bVector_BitVec_64_4 .ICC_AP0R_EL1 ∈ direct := inGroup6 (by decide)
theorem named_ICC_AP1R_EL1_NS : .bVector_BitVec_64_4 .ICC_AP1R_EL1_NS ∈ direct :=
  inGroup6 (by decide)
theorem named_ICC_AP1R_EL1_S : .bVector_BitVec_64_4 .ICC_AP1R_EL1_S ∈ direct := inGroup6 (by decide)
theorem named_ICC_BPR0_EL1 : .bBitVec_64 .ICC_BPR0_EL1 ∈ direct := inGroup6 (by decide)
theorem named_ICC_BPR1_EL1_NS : .bBitVec_64 .ICC_BPR1_EL1_NS ∈ direct := inGroup6 (by decide)
theorem named_ICC_BPR1_EL1_S : .bBitVec_64 .ICC_BPR1_EL1_S ∈ direct := inGroup6 (by decide)

private theorem inGroup7 {l : Loc} (h : l ∈ group7) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))
theorem named_ICC_CTLR_EL1_NS : .bBitVec_64 .ICC_CTLR_EL1_NS ∈ direct := inGroup7 (by decide)
theorem named_ICC_CTLR_EL1_S : .bBitVec_64 .ICC_CTLR_EL1_S ∈ direct := inGroup7 (by decide)
theorem named_ICC_CTLR_EL3 : .bBitVec_64 .ICC_CTLR_EL3 ∈ direct := inGroup7 (by decide)
theorem named_ICC_HPPIR0_EL1 : .bBitVec_64 .ICC_HPPIR0_EL1 ∈ direct := inGroup7 (by decide)
theorem named_ICC_HPPIR1_EL1 : .bBitVec_64 .ICC_HPPIR1_EL1 ∈ direct := inGroup7 (by decide)
theorem named_ICC_IAR0_EL1 : .bBitVec_64 .ICC_IAR0_EL1 ∈ direct := inGroup7 (by decide)
theorem named_ICC_IAR1_EL1 : .bBitVec_64 .ICC_IAR1_EL1 ∈ direct := inGroup7 (by decide)
theorem named_ICC_IGRPEN0_EL1 : .bBitVec_64 .ICC_IGRPEN0_EL1 ∈ direct := inGroup7 (by decide)
theorem named_ICC_IGRPEN1_EL1_NS : .bBitVec_64 .ICC_IGRPEN1_EL1_NS ∈ direct := inGroup7 (by decide)
theorem named_ICC_IGRPEN1_EL1_S : .bBitVec_64 .ICC_IGRPEN1_EL1_S ∈ direct := inGroup7 (by decide)
theorem named_ICC_IGRPEN1_EL3 : .bBitVec_64 .ICC_IGRPEN1_EL3 ∈ direct := inGroup7 (by decide)
theorem named_ICC_NMIAR1_EL1 : .bBitVec_64 .ICC_NMIAR1_EL1 ∈ direct := inGroup7 (by decide)
theorem named_ICC_PMR_EL1 : .bBitVec_64 .ICC_PMR_EL1 ∈ direct := inGroup7 (by decide)
theorem named_ICC_RPR_EL1 : .bBitVec_64 .ICC_RPR_EL1 ∈ direct := inGroup7 (by decide)
theorem named_ICC_SRE_EL1_NS : .bBitVec_64 .ICC_SRE_EL1_NS ∈ direct := inGroup7 (by decide)
theorem named_ICC_SRE_EL1_S : .bBitVec_64 .ICC_SRE_EL1_S ∈ direct := inGroup7 (by decide)
theorem named_ICC_SRE_EL2 : .bBitVec_64 .ICC_SRE_EL2 ∈ direct := inGroup7 (by decide)
theorem named_ICC_SRE_EL3 : .bBitVec_64 .ICC_SRE_EL3 ∈ direct := inGroup7 (by decide)
theorem named_ICH_AP0R_EL2 : .bVector_BitVec_64_4 .ICH_AP0R_EL2 ∈ direct := inGroup7 (by decide)
theorem named_ICH_AP1R_EL2 : .bVector_BitVec_64_4 .ICH_AP1R_EL2 ∈ direct := inGroup7 (by decide)
theorem named_ICH_EISR_EL2 : .bBitVec_64 .ICH_EISR_EL2 ∈ direct := inGroup7 (by decide)
theorem named_ICH_ELRSR_EL2 : .bBitVec_64 .ICH_ELRSR_EL2 ∈ direct := inGroup7 (by decide)
theorem named_ICH_HCR_EL2 : .bBitVec_64 .ICH_HCR_EL2 ∈ direct := inGroup7 (by decide)
theorem named_ICH_LR_EL2 : .bVector_BitVec_64_16 .ICH_LR_EL2 ∈ direct := inGroup7 (by decide)

private theorem inGroup8 {l : Loc} (h : l ∈ group8) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _
           (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))
theorem named_ICH_MISR_EL2 : .bBitVec_64 .ICH_MISR_EL2 ∈ direct := inGroup8 (by decide)
theorem named_ICH_VMCR_EL2 : .bBitVec_64 .ICH_VMCR_EL2 ∈ direct := inGroup8 (by decide)
theorem named_ICH_VTR_EL2 : .bBitVec_64 .ICH_VTR_EL2 ∈ direct := inGroup8 (by decide)
theorem named_ICV_AP0R_EL1 : .bVector_BitVec_64_4 .ICV_AP0R_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_AP1R_EL1 : .bVector_BitVec_64_4 .ICV_AP1R_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_BPR0_EL1 : .bBitVec_64 .ICV_BPR0_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_BPR1_EL1 : .bBitVec_64 .ICV_BPR1_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_CTLR_EL1 : .bBitVec_64 .ICV_CTLR_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_HPPIR0_EL1 : .bBitVec_64 .ICV_HPPIR0_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_HPPIR1_EL1 : .bBitVec_64 .ICV_HPPIR1_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_IAR0_EL1 : .bBitVec_64 .ICV_IAR0_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_IAR1_EL1 : .bBitVec_64 .ICV_IAR1_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_IGRPEN0_EL1 : .bBitVec_64 .ICV_IGRPEN0_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_IGRPEN1_EL1 : .bBitVec_64 .ICV_IGRPEN1_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_NMIAR1_EL1 : .bBitVec_64 .ICV_NMIAR1_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_PMR_EL1 : .bBitVec_64 .ICV_PMR_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ICV_RPR_EL1 : .bBitVec_64 .ICV_RPR_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ID_AA64AFR0_EL1 : .bBitVec_64 .ID_AA64AFR0_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ID_AA64AFR1_EL1 : .bBitVec_64 .ID_AA64AFR1_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ID_AA64DFR0_EL1 : .bBitVec_64 .ID_AA64DFR0_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ID_AA64DFR1_EL1 : .bBitVec_64 .ID_AA64DFR1_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ID_AA64ISAR0_EL1 : .bBitVec_64 .ID_AA64ISAR0_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ID_AA64ISAR1_EL1 : .bBitVec_64 .ID_AA64ISAR1_EL1 ∈ direct := inGroup8 (by decide)
theorem named_ID_AA64ISAR2_EL1 : .bBitVec_64 .ID_AA64ISAR2_EL1 ∈ direct := inGroup8 (by decide)

private theorem inGroup9 {l : Loc} (h : l ∈ group9) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))
theorem named_ID_AA64MMFR0_EL1 : .bBitVec_64 .ID_AA64MMFR0_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AA64MMFR1_EL1 : .bBitVec_64 .ID_AA64MMFR1_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AA64MMFR2_EL1 : .bBitVec_64 .ID_AA64MMFR2_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AA64MMFR3_EL1 : .bBitVec_64 .ID_AA64MMFR3_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AA64MMFR4_EL1 : .bBitVec_64 .ID_AA64MMFR4_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AA64PFR0_EL1 : .bBitVec_64 .ID_AA64PFR0_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AA64PFR1_EL1 : .bBitVec_64 .ID_AA64PFR1_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AA64PFR2_EL1 : .bBitVec_64 .ID_AA64PFR2_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AA64SMFR0_EL1 : .bBitVec_64 .ID_AA64SMFR0_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AA64ZFR0_EL1 : .bBitVec_64 .ID_AA64ZFR0_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_AFR0_EL1 : .bBitVec_64 .ID_AFR0_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_DFR0_EL1 : .bBitVec_64 .ID_DFR0_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_DFR1_EL1 : .bBitVec_64 .ID_DFR1_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_ISAR0_EL1 : .bBitVec_64 .ID_ISAR0_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_ISAR1_EL1 : .bBitVec_64 .ID_ISAR1_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_ISAR2_EL1 : .bBitVec_64 .ID_ISAR2_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_ISAR3_EL1 : .bBitVec_64 .ID_ISAR3_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_ISAR4_EL1 : .bBitVec_64 .ID_ISAR4_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_ISAR5_EL1 : .bBitVec_64 .ID_ISAR5_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_ISAR6_EL1 : .bBitVec_64 .ID_ISAR6_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_MMFR0_EL1 : .bBitVec_64 .ID_MMFR0_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_MMFR1_EL1 : .bBitVec_64 .ID_MMFR1_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_MMFR2_EL1 : .bBitVec_64 .ID_MMFR2_EL1 ∈ direct := inGroup9 (by decide)
theorem named_ID_MMFR3_EL1 : .bBitVec_64 .ID_MMFR3_EL1 ∈ direct := inGroup9 (by decide)

private theorem inGroup10 {l : Loc} (h : l ∈ group10) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _
         (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))
theorem named_ID_MMFR4_EL1 : .bBitVec_64 .ID_MMFR4_EL1 ∈ direct := inGroup10 (by decide)
theorem named_ID_MMFR5_EL1 : .bBitVec_64 .ID_MMFR5_EL1 ∈ direct := inGroup10 (by decide)
theorem named_ID_PFR0_EL1 : .bBitVec_64 .ID_PFR0_EL1 ∈ direct := inGroup10 (by decide)
theorem named_ID_PFR1_EL1 : .bBitVec_64 .ID_PFR1_EL1 ∈ direct := inGroup10 (by decide)
theorem named_ID_PFR2_EL1 : .bBitVec_64 .ID_PFR2_EL1 ∈ direct := inGroup10 (by decide)
theorem named_IFSR32_EL2 : .bBitVec_64 .IFSR32_EL2 ∈ direct := inGroup10 (by decide)
theorem named_ISR_EL1 : .bBitVec_64 .ISR_EL1 ∈ direct := inGroup10 (by decide)
theorem named_LORC_EL1 : .bBitVec_64 .LORC_EL1 ∈ direct := inGroup10 (by decide)
theorem named_LOREA_EL1 : .bBitVec_64 .LOREA_EL1 ∈ direct := inGroup10 (by decide)
theorem named_LORID_EL1 : .bBitVec_64 .LORID_EL1 ∈ direct := inGroup10 (by decide)
theorem named_LORN_EL1 : .bBitVec_64 .LORN_EL1 ∈ direct := inGroup10 (by decide)
theorem named_LORSA_EL1 : .bBitVec_64 .LORSA_EL1 ∈ direct := inGroup10 (by decide)
theorem named_MAIR2_EL1 : .bBitVec_64 .MAIR2_EL1 ∈ direct := inGroup10 (by decide)
theorem named_MAIR2_EL2 : .bBitVec_64 .MAIR2_EL2 ∈ direct := inGroup10 (by decide)
theorem named_MAIR2_EL3 : .bBitVec_64 .MAIR2_EL3 ∈ direct := inGroup10 (by decide)
theorem named_MAIR_EL1 : .bBitVec_64 .MAIR_EL1 ∈ direct := inGroup10 (by decide)
theorem named_MAIR_EL2 : .bBitVec_64 .MAIR_EL2 ∈ direct := inGroup10 (by decide)
theorem named_MAIR_EL3 : .bBitVec_64 .MAIR_EL3 ∈ direct := inGroup10 (by decide)
theorem named_MDCCINT_EL1 : .bBitVec_64 .MDCCINT_EL1 ∈ direct := inGroup10 (by decide)
theorem named_MDCCSR_EL0 : .bBitVec_64 .MDCCSR_EL0 ∈ direct := inGroup10 (by decide)
theorem named_MDCR_EL2 : .bBitVec_64 .MDCR_EL2 ∈ direct := inGroup10 (by decide)
theorem named_MDCR_EL3 : .bBitVec_64 .MDCR_EL3 ∈ direct := inGroup10 (by decide)
theorem named_MDRAR_EL1 : .bBitVec_64 .MDRAR_EL1 ∈ direct := inGroup10 (by decide)
theorem named_MDSCR_EL1 : .bBitVec_64 .MDSCR_EL1 ∈ direct := inGroup10 (by decide)

private theorem inGroup11 {l : Loc} (h : l ∈ group11) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))
theorem named_MDSELR_EL1 : .bBitVec_64 .MDSELR_EL1 ∈ direct := inGroup11 (by decide)
theorem named_MECIDR_EL2 : .bBitVec_64 .MECIDR_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MECID_A0_EL2 : .bBitVec_64 .MECID_A0_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MECID_A1_EL2 : .bBitVec_64 .MECID_A1_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MECID_P0_EL2 : .bBitVec_64 .MECID_P0_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MECID_P1_EL2 : .bBitVec_64 .MECID_P1_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MECID_RL_A_EL3 : .bBitVec_64 .MECID_RL_A_EL3 ∈ direct := inGroup11 (by decide)
theorem named_MFAR_EL3 : .bBitVec_64 .MFAR_EL3 ∈ direct := inGroup11 (by decide)
theorem named_MIDR_EL1 : .bBitVec_64 .MIDR_EL1 ∈ direct := inGroup11 (by decide)
theorem named_MPAM0_EL1 : .bBitVec_64 .MPAM0_EL1 ∈ direct := inGroup11 (by decide)
theorem named_MPAM2_EL2 : .bBitVec_64 .MPAM2_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMHCR_EL2 : .bBitVec_64 .MPAMHCR_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMIDR_EL1 : .bBitVec_64 .MPAMIDR_EL1 ∈ direct := inGroup11 (by decide)
theorem named_MPAMSM_EL1 : .bBitVec_64 .MPAMSM_EL1 ∈ direct := inGroup11 (by decide)
theorem named_MPAMVPM0_EL2 : .bBitVec_64 .MPAMVPM0_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMVPM1_EL2 : .bBitVec_64 .MPAMVPM1_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMVPM2_EL2 : .bBitVec_64 .MPAMVPM2_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMVPM3_EL2 : .bBitVec_64 .MPAMVPM3_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMVPM4_EL2 : .bBitVec_64 .MPAMVPM4_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMVPM5_EL2 : .bBitVec_64 .MPAMVPM5_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMVPM6_EL2 : .bBitVec_64 .MPAMVPM6_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMVPM7_EL2 : .bBitVec_64 .MPAMVPM7_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPAMVPMV_EL2 : .bBitVec_64 .MPAMVPMV_EL2 ∈ direct := inGroup11 (by decide)
theorem named_MPIDR_EL1 : .bBitVec_64 .MPIDR_EL1 ∈ direct := inGroup11 (by decide)

private theorem inGroup12 {l : Loc} (h : l ∈ group12) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))
theorem named_MVFR0_EL1 : .bBitVec_64 .MVFR0_EL1 ∈ direct := inGroup12 (by decide)
theorem named_MVFR1_EL1 : .bBitVec_64 .MVFR1_EL1 ∈ direct := inGroup12 (by decide)
theorem named_MVFR2_EL1 : .bBitVec_64 .MVFR2_EL1 ∈ direct := inGroup12 (by decide)
theorem named_NUM_BREAKPOINTS : .bInt .NUM_BREAKPOINTS ∈ direct := inGroup12 (by decide)
theorem named_NUM_WATCHPOINTS : .bInt .NUM_WATCHPOINTS ∈ direct := inGroup12 (by decide)
theorem named_OSDLR_EL1 : .bBitVec_64 .OSDLR_EL1 ∈ direct := inGroup12 (by decide)
theorem named_OSDTRRX_EL1 : .bBitVec_64 .OSDTRRX_EL1 ∈ direct := inGroup12 (by decide)
theorem named_OSDTRTX_EL1 : .bBitVec_64 .OSDTRTX_EL1 ∈ direct := inGroup12 (by decide)
theorem named_OSECCR_EL1 : .bBitVec_64 .OSECCR_EL1 ∈ direct := inGroup12 (by decide)
theorem named_OSLSR_EL1 : .bBitVec_64 .OSLSR_EL1 ∈ direct := inGroup12 (by decide)
theorem named_PAR_NS : .bBitVec_64 .PAR_NS ∈ direct := inGroup12 (by decide)
theorem named_PAR_S : .bBitVec_64 .PAR_S ∈ direct := inGroup12 (by decide)
theorem named_PFAR_EL1 : .bBitVec_64 .PFAR_EL1 ∈ direct := inGroup12 (by decide)
theorem named_PFAR_EL2 : .bBitVec_64 .PFAR_EL2 ∈ direct := inGroup12 (by decide)
theorem named_PIRE0_EL1 : .bBitVec_64 .PIRE0_EL1 ∈ direct := inGroup12 (by decide)
theorem named_PIRE0_EL2 : .bBitVec_64 .PIRE0_EL2 ∈ direct := inGroup12 (by decide)
theorem named_PIR_EL1 : .bBitVec_64 .PIR_EL1 ∈ direct := inGroup12 (by decide)
theorem named_PIR_EL2 : .bBitVec_64 .PIR_EL2 ∈ direct := inGroup12 (by decide)
theorem named_PIR_EL3 : .bBitVec_64 .PIR_EL3 ∈ direct := inGroup12 (by decide)
theorem named_PMBIDR_EL1 : .bBitVec_64 .PMBIDR_EL1 ∈ direct := inGroup12 (by decide)
theorem named_PMBLIMITR_EL1 : .bBitVec_64 .PMBLIMITR_EL1 ∈ direct := inGroup12 (by decide)
theorem named_PMBPTR_EL1 : .bBitVec_64 .PMBPTR_EL1 ∈ direct := inGroup12 (by decide)
theorem named_PMBSR_EL1 : .bBitVec_64 .PMBSR_EL1 ∈ direct := inGroup12 (by decide)
theorem named_PMCCFILTR_EL0 : .bBitVec_64 .PMCCFILTR_EL0 ∈ direct := inGroup12 (by decide)

private theorem inGroup13 {l : Loc} (h : l ∈ group13) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
theorem named_PMCCNTR_EL0 : .bBitVec_64 .PMCCNTR_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMCCNTSVR_EL1 : .bBitVec_64 .PMCCNTSVR_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMCEID0_EL0 : .bBitVec_64 .PMCEID0_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMCEID1_EL0 : .bBitVec_64 .PMCEID1_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMCNTENCLR_EL0 : .bBitVec_64 .PMCNTENCLR_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMCNTENSET_EL0 : .bBitVec_64 .PMCNTENSET_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMCR_EL0 : .bBitVec_64 .PMCR_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMECR_EL1 : .bBitVec_64 .PMECR_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMEVCNTR_EL0 : .bVector_BitVec_64_32 .PMEVCNTR_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMEVCNTSVR_EL1 : .field .PMEVCNTSVR_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMEVTYPER_EL0 : .bVector_BitVec_64_32 .PMEVTYPER_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMIAR_EL1 : .bBitVec_64 .PMIAR_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMICFILTR_EL0 : .bBitVec_64 .PMICFILTR_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMICNTR_EL0 : .bBitVec_64 .PMICNTR_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMICNTSVR_EL1 : .bBitVec_64 .PMICNTSVR_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMINTENCLR_EL1 : .bBitVec_64 .PMINTENCLR_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMINTENSET_EL1 : .bBitVec_64 .PMINTENSET_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMMIR_EL1 : .bBitVec_64 .PMMIR_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMOVSCLR_EL0 : .bBitVec_64 .PMOVSCLR_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMOVSSET_EL0 : .bBitVec_64 .PMOVSSET_EL0 ∈ direct := inGroup13 (by decide)
theorem named_PMSCR_EL1 : .bBitVec_64 .PMSCR_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMSCR_EL2 : .bBitVec_64 .PMSCR_EL2 ∈ direct := inGroup13 (by decide)
theorem named_PMSDSFR_EL1 : .bBitVec_64 .PMSDSFR_EL1 ∈ direct := inGroup13 (by decide)
theorem named_PMSELR_EL0 : .bBitVec_64 .PMSELR_EL0 ∈ direct := inGroup13 (by decide)

private theorem inGroup14 {l : Loc} (h : l ∈ group14) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
theorem named_PMSEVFR_EL1 : .bBitVec_64 .PMSEVFR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_PMSFCR_EL1 : .bBitVec_64 .PMSFCR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_PMSICR_EL1 : .bBitVec_64 .PMSICR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_PMSIDR_EL1 : .bBitVec_64 .PMSIDR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_PMSIRR_EL1 : .bBitVec_64 .PMSIRR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_PMSLATFR_EL1 : .bBitVec_64 .PMSLATFR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_PMSNEVFR_EL1 : .bBitVec_64 .PMSNEVFR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_PMSSCR_EL1 : .bBitVec_64 .PMSSCR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_PMUACR_EL1 : .bBitVec_64 .PMUACR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_PMUSERENR_EL0 : .bBitVec_64 .PMUSERENR_EL0 ∈ direct := inGroup14 (by decide)
theorem named_POR_EL0 : .bBitVec_64 .POR_EL0 ∈ direct := inGroup14 (by decide)
theorem named_POR_EL1 : .bBitVec_64 .POR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_POR_EL2 : .bBitVec_64 .POR_EL2 ∈ direct := inGroup14 (by decide)
theorem named_POR_EL3 : .bBitVec_64 .POR_EL3 ∈ direct := inGroup14 (by decide)
theorem named_PhysicalCount : .field .PhysicalCount ∈ direct := inGroup14 (by decide)
theorem named_RCWMASK_EL1 : .bBitVec_128 .RCWMASK_EL1 ∈ direct := inGroup14 (by decide)
theorem named_RCWSMASK_EL1 : .bBitVec_128 .RCWSMASK_EL1 ∈ direct := inGroup14 (by decide)
theorem named_REVIDR_EL1 : .bBitVec_64 .REVIDR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_RGSR_EL1 : .bBitVec_64 .RGSR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_RMR_EL1 : .bBitVec_64 .RMR_EL1 ∈ direct := inGroup14 (by decide)
theorem named_RMR_EL2 : .bBitVec_64 .RMR_EL2 ∈ direct := inGroup14 (by decide)
theorem named_RMR_EL3 : .bBitVec_64 .RMR_EL3 ∈ direct := inGroup14 (by decide)
theorem named_RNDR : .bBitVec_64 .RNDR ∈ direct := inGroup14 (by decide)
theorem named_RNDRRS : .bBitVec_64 .RNDRRS ∈ direct := inGroup14 (by decide)

private theorem inGroup15 {l : Loc} (h : l ∈ group15) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem named_RVBAR_EL1 : .bBitVec_64 .RVBAR_EL1 ∈ direct := inGroup15 (by decide)
theorem named_RVBAR_EL2 : .bBitVec_64 .RVBAR_EL2 ∈ direct := inGroup15 (by decide)
theorem named_RVBAR_EL3 : .bBitVec_64 .RVBAR_EL3 ∈ direct := inGroup15 (by decide)
theorem named_Records_INF : .bVector_BitVec_64_64 .Records_INF ∈ direct := inGroup15 (by decide)
theorem named_Records_SRC : .bVector_BitVec_64_64 .Records_SRC ∈ direct := inGroup15 (by decide)
theorem named_Records_TGT : .bVector_BitVec_64_64 .Records_TGT ∈ direct := inGroup15 (by decide)
theorem named_S2PIR_EL2 : .bBitVec_64 .S2PIR_EL2 ∈ direct := inGroup15 (by decide)
theorem named_S2POR_EL1 : .bBitVec_64 .S2POR_EL1 ∈ direct := inGroup15 (by decide)
theorem named_SCR_EL3 : .bBitVec_64 .SCR_EL3 ∈ direct := inGroup15 (by decide)
theorem named_SCTLR2_EL1 : .bBitVec_64 .SCTLR2_EL1 ∈ direct := inGroup15 (by decide)
theorem named_SCTLR2_EL2 : .bBitVec_64 .SCTLR2_EL2 ∈ direct := inGroup15 (by decide)
theorem named_SCTLR2_EL3 : .bBitVec_64 .SCTLR2_EL3 ∈ direct := inGroup15 (by decide)
theorem named_SCTLR_EL1 : .bBitVec_64 .SCTLR_EL1 ∈ direct := inGroup15 (by decide)
theorem named_SCTLR_EL2 : .bBitVec_64 .SCTLR_EL2 ∈ direct := inGroup15 (by decide)
theorem named_SCTLR_EL3 : .bBitVec_64 .SCTLR_EL3 ∈ direct := inGroup15 (by decide)
theorem named_SCXTNUM_EL0 : .bBitVec_64 .SCXTNUM_EL0 ∈ direct := inGroup15 (by decide)
theorem named_SCXTNUM_EL1 : .bBitVec_64 .SCXTNUM_EL1 ∈ direct := inGroup15 (by decide)
theorem named_SCXTNUM_EL2 : .bBitVec_64 .SCXTNUM_EL2 ∈ direct := inGroup15 (by decide)
theorem named_SCXTNUM_EL3 : .bBitVec_64 .SCXTNUM_EL3 ∈ direct := inGroup15 (by decide)
theorem named_SDER32_EL2 : .bBitVec_64 .SDER32_EL2 ∈ direct := inGroup15 (by decide)
theorem named_SMCR_EL1 : .bBitVec_64 .SMCR_EL1 ∈ direct := inGroup15 (by decide)
theorem named_SMCR_EL2 : .bBitVec_64 .SMCR_EL2 ∈ direct := inGroup15 (by decide)
theorem named_SMCR_EL3 : .bBitVec_64 .SMCR_EL3 ∈ direct := inGroup15 (by decide)
theorem named_SMIDR_EL1 : .bBitVec_64 .SMIDR_EL1 ∈ direct := inGroup15 (by decide)

private theorem inGroup16 {l : Loc} (h : l ∈ group16) : l ∈ direct :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem named_SMPRIMAP_EL2 : .bBitVec_64 .SMPRIMAP_EL2 ∈ direct := inGroup16 (by decide)
theorem named_SMPRI_EL1 : .bBitVec_64 .SMPRI_EL1 ∈ direct := inGroup16 (by decide)
theorem named_SPMACCESSR_EL1 : .bBitVec_64 .SPMACCESSR_EL1 ∈ direct := inGroup16 (by decide)
theorem named_SPMACCESSR_EL2 : .bBitVec_64 .SPMACCESSR_EL2 ∈ direct := inGroup16 (by decide)
theorem named_SPMACCESSR_EL3 : .bBitVec_64 .SPMACCESSR_EL3 ∈ direct := inGroup16 (by decide)
theorem named_SPMSELR_EL0 : .bBitVec_64 .SPMSELR_EL0 ∈ direct := inGroup16 (by decide)
theorem named_SPSR_EL1 : .bBitVec_64 .SPSR_EL1 ∈ direct := inGroup16 (by decide)
theorem named_SPSR_EL2 : .bBitVec_64 .SPSR_EL2 ∈ direct := inGroup16 (by decide)
theorem named_SPSR_EL3 : .bBitVec_64 .SPSR_EL3 ∈ direct := inGroup16 (by decide)
theorem named_SPSR_abt : .bBitVec_64 .SPSR_abt ∈ direct := inGroup16 (by decide)
theorem named_SPSR_fiq : .bBitVec_64 .SPSR_fiq ∈ direct := inGroup16 (by decide)
theorem named_SPSR_irq : .bBitVec_64 .SPSR_irq ∈ direct := inGroup16 (by decide)
theorem named_SPSR_und : .bBitVec_64 .SPSR_und ∈ direct := inGroup16 (by decide)
theorem named_SP_EL0 : .field .SP_EL0 ∈ direct := inGroup16 (by decide)
theorem named_SP_EL1 : .field .SP_EL1 ∈ direct := inGroup16 (by decide)
theorem named_SP_EL2 : .field .SP_EL2 ∈ direct := inGroup16 (by decide)
theorem named_TCR2_EL1 : .bBitVec_64 .TCR2_EL1 ∈ direct := inGroup16 (by decide)
theorem named_TCR2_EL2 : .bBitVec_64 .TCR2_EL2 ∈ direct := inGroup16 (by decide)
theorem named_TCR_EL1 : .bBitVec_64 .TCR_EL1 ∈ direct := inGroup16 (by decide)
theorem named_TCR_EL2 : .bBitVec_64 .TCR_EL2 ∈ direct := inGroup16 (by decide)
theorem named_TCR_EL3 : .bBitVec_64 .TCR_EL3 ∈ direct := inGroup16 (by decide)
theorem named_TFSRE0_EL1 : .bBitVec_64 .TFSRE0_EL1 ∈ direct := inGroup16 (by decide)
theorem named_TFSR_EL1 : .bBitVec_64 .TFSR_EL1 ∈ direct := inGroup16 (by decide)
theorem named_TFSR_EL2 : .bBitVec_64 .TFSR_EL2 ∈ direct := inGroup16 (by decide)

private theorem inGroup17 {l : Loc} (h : l ∈ group17) : l ∈ direct :=
  List.mem_append_left _ (List.mem_append_right _ h)
theorem named_TFSR_EL3 : .bBitVec_64 .TFSR_EL3 ∈ direct := inGroup17 (by decide)
theorem named_TPIDR2_EL0 : .bBitVec_64 .TPIDR2_EL0 ∈ direct := inGroup17 (by decide)
theorem named_TPIDRRO_EL0 : .bBitVec_64 .TPIDRRO_EL0 ∈ direct := inGroup17 (by decide)
theorem named_TPIDR_EL0 : .bBitVec_64 .TPIDR_EL0 ∈ direct := inGroup17 (by decide)
theorem named_TPIDR_EL1 : .bBitVec_64 .TPIDR_EL1 ∈ direct := inGroup17 (by decide)
theorem named_TPIDR_EL2 : .bBitVec_64 .TPIDR_EL2 ∈ direct := inGroup17 (by decide)
theorem named_TPIDR_EL3 : .bBitVec_64 .TPIDR_EL3 ∈ direct := inGroup17 (by decide)
theorem named_TRFCR_EL1 : .bBitVec_64 .TRFCR_EL1 ∈ direct := inGroup17 (by decide)
theorem named_TRFCR_EL2 : .bBitVec_64 .TRFCR_EL2 ∈ direct := inGroup17 (by decide)
theorem named_TSTATE : .field .TSTATE ∈ direct := inGroup17 (by decide)
theorem named_TTBR0_EL3 : .bBitVec_64 .TTBR0_EL3 ∈ direct := inGroup17 (by decide)
theorem named_TTBR1_EL2 : .bBitVec_128 .TTBR1_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VBAR_EL1 : .bBitVec_64 .VBAR_EL1 ∈ direct := inGroup17 (by decide)
theorem named_VBAR_EL2 : .bBitVec_64 .VBAR_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VBAR_EL3 : .bBitVec_64 .VBAR_EL3 ∈ direct := inGroup17 (by decide)
theorem named_VDISR_EL2 : .bBitVec_64 .VDISR_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VMECID_A_EL2 : .bBitVec_64 .VMECID_A_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VMECID_P_EL2 : .bBitVec_64 .VMECID_P_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VMPIDR_EL2 : .bBitVec_64 .VMPIDR_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VNCR_EL2 : .bBitVec_64 .VNCR_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VPIDR_EL2 : .bBitVec_64 .VPIDR_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VSESR_EL2 : .bBitVec_64 .VSESR_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VSTCR_EL2 : .bBitVec_64 .VSTCR_EL2 ∈ direct := inGroup17 (by decide)
theorem named_VSTTBR_EL2 : .bBitVec_64 .VSTTBR_EL2 ∈ direct := inGroup17 (by decide)

private theorem inGroup18 {l : Loc} (h : l ∈ group18) : l ∈ direct := List.mem_append_right _ h
theorem named_VTCR_EL2 : .bBitVec_64 .VTCR_EL2 ∈ direct := inGroup18 (by decide)
theorem named_ZCR_EL1 : .bBitVec_64 .ZCR_EL1 ∈ direct := inGroup18 (by decide)
theorem named_ZCR_EL2 : .bBitVec_64 .ZCR_EL2 ∈ direct := inGroup18 (by decide)
theorem named_ZCR_EL3 : .bBitVec_64 .ZCR_EL3 ∈ direct := inGroup18 (by decide)
theorem named__AMEVCNTR0_EL0 : .bVector_BitVec_64_4 ._AMEVCNTR0_EL0 ∈ direct :=
  inGroup18 (by decide)
theorem named__CNTVOFF : .bBitVec_64 ._CNTVOFF ∈ direct := inGroup18 (by decide)
theorem named__DBGDTR_EL0 : .bBitVec_64 ._DBGDTR_EL0 ∈ direct := inGroup18 (by decide)
theorem named__MPAM1_EL1 : .bBitVec_64 ._MPAM1_EL1 ∈ direct := inGroup18 (by decide)
theorem named__MPAM3_EL3 : .bBitVec_64 ._MPAM3_EL3 ∈ direct := inGroup18 (by decide)
theorem named__PAR_EL1 : .bBitVec_128 ._PAR_EL1 ∈ direct := inGroup18 (by decide)
theorem named___DCACHE_CCSIDR_RESET : .bVector_BitVec_64_7 .__DCACHE_CCSIDR_RESET ∈ direct :=
  inGroup18 (by decide)
theorem named___GIC_Pending : .bOption_InterruptID .__GIC_Pending ∈ direct := inGroup18 (by decide)
theorem named___ICACHE_CCSIDR_RESET : .bVector_BitVec_64_7 .__ICACHE_CCSIDR_RESET ∈ direct :=
  inGroup18 (by decide)
theorem named___g1_activity_monitor_implemented : .bBitVec_16 .__g1_activity_monitor_implemented ∈
    direct :=
  inGroup18 (by decide)
theorem named___g1_activity_monitor_offset_implemented : .bBitVec_16
    .__g1_activity_monitor_offset_implemented ∈ direct :=
  inGroup18 (by decide)
theorem named___trcclaim_tags : .bBitVec_32 .__trcclaim_tags ∈ direct := inGroup18 (by decide)

elab "system_read_member" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some loc := target.getAppArgs.find? (fun x =>
      x.getAppNumArgs == 1 && x.getAppFn.constName?.any (fun n => (`IsaWitness.Std.Loc).isPrefixOf
                                                         n)) |
    throwError "No literal typed location"
  let some key := loc.getAppArgs.back?.bind Expr.constName? | throwError "No literal register key"
  let lemma := Name.str `IsaWitness.Std.UserView.ConcreteSystemReadScope
      ("named_" ++ key.getString!)
  unless (← getEnv).contains lemma do throwError "Register key is outside this direct scope: {key}"
  let proof ← mkAppM ``ConcreteSystemAgreement.directIn #[mkConst lemma]
  goal.assign proof

end
end IsaWitness.Std.UserView.ConcreteSystemReadScope
