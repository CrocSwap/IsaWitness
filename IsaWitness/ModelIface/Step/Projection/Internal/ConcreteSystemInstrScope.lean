/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemInstrScope
open IsaWitness.Std IsaWitness.Std.UserView
open Lean Elab Tactic Meta
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
@[expose] public section

def group0 : List Loc :=
  [.bBitVec_64 .BRBIDR0_EL1,
   .bBitVec_64 .BRBINFINJ_EL1,
   .bBitVec_64 .BRBSRCINJ_EL1,
   .bBitVec_64 .BRBTGTINJ_EL1,
   .bBitVec_64 .CLIDR_EL1,
   .bBitVec_64 .CONTEXTIDR_EL1,
   .bBitVec_32 .CONTEXTIDR_S,
   .bBitVec_64 .CPACR_EL1,
   .bBitVec_64 .CPTR_EL2,
   .bBitVec_64 .CPTR_EL3,
   .bBitVec_64 .CTR_EL0,
   .bBitVec_64 .DACR32_EL2,
   .bBitVec_32 .DACR_S,
   .bBitVec_64 .DCZID_EL0,
   .bBitVec_64 .ELR_EL1,
   .bBitVec_64 .ELR_EL2,
   .bBitVec_64 .ELR_EL3,
   .bBitVec_64 .GCSCRE0_EL1,
   .bBitVec_64 .GCSCR_EL1,
   .bBitVec_64 .GCSCR_EL2,
   .bBitVec_64 .GCSCR_EL3,
   .bBitVec_64 .GCSPR_EL0,
   .bBitVec_64 .GCSPR_EL1,
   .bBitVec_64 .GCSPR_EL2]

def group1 : List Loc :=
  [.bBitVec_64 .GCSPR_EL3,
   .bBitVec_64 .GPCCR_EL3,
   .bBitVec_64 .GPTBR_EL3,
   .bBitVec_64 .HCRX_EL2,
   .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .HFGITR_EL2,
   .bBitVec_64 .HTTBR,
   .bBitVec_64 .MAIR2_EL1,
   .bBitVec_64 .MAIR2_EL2,
   .bBitVec_64 .MAIR2_EL3,
   .bBitVec_64 .MAIR_EL1,
   .bBitVec_64 .MAIR_EL2,
   .bBitVec_64 .MAIR_EL3,
   .bBitVec_64 .MDCCSR_EL0,
   .bBitVec_64 .MDCR_EL2,
   .bBitVec_64 .MDCR_EL3,
   .bBitVec_64 .MECID_A0_EL2,
   .bBitVec_64 .MECID_A1_EL2,
   .bBitVec_64 .MECID_P0_EL2,
   .bBitVec_64 .MECID_P1_EL2,
   .bBitVec_64 .MECID_RL_A_EL3,
   .bBitVec_64 .MPAM0_EL1,
   .bBitVec_64 .MPAM2_EL2,
   .bBitVec_64 .MPAMHCR_EL2]

def group2 : List Loc :=
  [.bBitVec_64 .MPAMIDR_EL1,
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
   .bBitVec_32 .NMRR_S,
   .bInt .NUM_BREAKPOINTS,
   .bInt .NUM_WATCHPOINTS,
   .bBitVec_64 .PAR_NS,
   .bBitVec_64 .PAR_S,
   .bBitVec_64 .PIRE0_EL1,
   .bBitVec_64 .PIRE0_EL2,
   .bBitVec_64 .PIR_EL1,
   .bBitVec_64 .PIR_EL2,
   .bBitVec_64 .PIR_EL3,
   .bBitVec_64 .PMBLIMITR_EL1,
   .bBitVec_64 .PMBSR_EL1,
   .bBitVec_64 .PMSCR_EL1]

def group3 : List Loc :=
  [.bBitVec_64 .PMSCR_EL2,
   .bBitVec_64 .POR_EL0,
   .bBitVec_64 .POR_EL1,
   .bBitVec_64 .POR_EL2,
   .bBitVec_64 .POR_EL3,
   .bBitVec_32 .PRRR_S,
   .field .PhysicalCount,
   .bVector_BitVec_64_64 .Records_INF,
   .bVector_BitVec_64_64 .Records_SRC,
   .bVector_BitVec_64_64 .Records_TGT,
   .bBitVec_64 .S2PIR_EL2,
   .bBitVec_64 .S2POR_EL1,
   .bBitVec_32 .SCR,
   .bBitVec_64 .SCR_EL3,
   .bBitVec_64 .SCTLR2_EL2,
   .bBitVec_64 .SCTLR2_EL3,
   .bBitVec_64 .SCTLR_EL1,
   .bBitVec_64 .SCTLR_EL2,
   .bBitVec_64 .SCTLR_EL3,
   .bBitVec_32 .SCTLR_S,
   .bBitVec_64 .SMCR_EL1,
   .bBitVec_64 .SMCR_EL2,
   .bBitVec_64 .SMCR_EL3,
   .bVector_BitVec_64_32 .SPESampleAddress]

def group4 : List Loc :=
  [.bVector_Bool_32 .SPESampleAddressValid,
   .bBool .SPESampleInFlight,
   .bBitVec_8 .SPESampleSubclass,
   .bBool .SPESampleSubclassValid,
   .bBitVec_64 .SPSR_EL1,
   .bBitVec_64 .SPSR_EL2,
   .bBitVec_64 .SPSR_EL3,
   .bBitVec_64 .SPSR_abt,
   .bBitVec_64 .SPSR_fiq,
   .bBitVec_64 .SPSR_irq,
   .bBitVec_32 .SPSR_mon,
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
   .field .TSTATE,
   .bBitVec_32 .TTBCR2_S,
   .bBitVec_32 .TTBCR_S]

def group5 : List Loc :=
  [.bBitVec_64 .TTBR0_EL3,
   .bBitVec_64 .TTBR0_NS,
   .bBitVec_64 .TTBR0_S,
   .bBitVec_128 .TTBR1_EL2,
   .bBitVec_64 .TTBR1_NS,
   .bBitVec_64 .TTBR1_S,
   .bBitVec_64 .VMECID_A_EL2,
   .bBitVec_64 .VMECID_P_EL2,
   .bBitVec_64 .VSTCR_EL2,
   .bBitVec_64 .VSTTBR_EL2,
   .bBitVec_64 .VTCR_EL2,
   .bBitVec_64 .VTTBR,
   .bBitVec_64 .ZCR_EL1,
   .bBitVec_64 .ZCR_EL2,
   .bBitVec_64 .ZCR_EL3,
   .bBitVec_32 ._CONTEXTIDR_NS,
   .bBitVec_32 ._CPACR,
   .bBitVec_32 ._DACR_NS,
   .bBitVec_32 ._EDSCR,
   .bBitVec_32 ._HCPTR,
   .bBitVec_32 ._HCR,
   .bBitVec_32 ._HCR2,
   .bBitVec_32 ._HMAIR0,
   .bBitVec_32 ._HMAIR1]

def group6 : List Loc :=
  [.bBitVec_32 ._HSCTLR,
   .bBitVec_32 ._HTCR,
   .bBitVec_32 ._MAIR0_NS,
   .bBitVec_32 ._MAIR0_S,
   .bBitVec_32 ._MAIR1_NS,
   .bBitVec_32 ._MAIR1_S,
   .bBitVec_64 ._MPAM1_EL1,
   .bBitVec_64 ._MPAM3_EL3,
   .bBitVec_32 ._NMRR_NS,
   .bBitVec_128 ._PAR_EL1,
   .field ._PC,
   .bBitVec_32 ._PRRR_NS,
   .bBitVec_32 ._SCTLR_NS,
   .bBitVec_32 ._SPSR_hyp,
   .bBitVec_32 ._SPSR_svc,
   .bBitVec_32 ._TTBCR2_NS,
   .bBitVec_32 ._TTBCR_NS,
   .bBitVec_128 ._TTBR0_EL1,
   .bBitVec_128 ._TTBR0_EL2,
   .bBitVec_128 ._TTBR1_EL1,
   .bBitVec_32 ._VTCR,
   .bBitVec_128 ._VTTBR_EL2,
   .bBitVec_32 .__ThisInstr,
   .bInt .__max_implemented_smeveclen]

def group7 : List Loc :=
  [.bInt .__max_implemented_sveveclen,
   .bInt .__num_ctx_breakpoints,
   .bBool .__tlb_enabled]

@[expose] def direct : List Loc :=
  group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7

private theorem inGroup0 {l : Loc} (h : l ∈ group0) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (h)))))))
theorem named_BRBIDR0_EL1 : .bBitVec_64 .BRBIDR0_EL1 ∈ direct := inGroup0 (by decide)
theorem named_BRBINFINJ_EL1 : .bBitVec_64 .BRBINFINJ_EL1 ∈ direct := inGroup0 (by decide)
theorem named_BRBSRCINJ_EL1 : .bBitVec_64 .BRBSRCINJ_EL1 ∈ direct := inGroup0 (by decide)
theorem named_BRBTGTINJ_EL1 : .bBitVec_64 .BRBTGTINJ_EL1 ∈ direct := inGroup0 (by decide)
theorem named_CLIDR_EL1 : .bBitVec_64 .CLIDR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_CONTEXTIDR_EL1 : .bBitVec_64 .CONTEXTIDR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_CONTEXTIDR_S : .bBitVec_32 .CONTEXTIDR_S ∈ direct := inGroup0 (by decide)
theorem named_CPACR_EL1 : .bBitVec_64 .CPACR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_CPTR_EL2 : .bBitVec_64 .CPTR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_CPTR_EL3 : .bBitVec_64 .CPTR_EL3 ∈ direct := inGroup0 (by decide)
theorem named_CTR_EL0 : .bBitVec_64 .CTR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_DACR32_EL2 : .bBitVec_64 .DACR32_EL2 ∈ direct := inGroup0 (by decide)
theorem named_DACR_S : .bBitVec_32 .DACR_S ∈ direct := inGroup0 (by decide)
theorem named_DCZID_EL0 : .bBitVec_64 .DCZID_EL0 ∈ direct := inGroup0 (by decide)
theorem named_ELR_EL1 : .bBitVec_64 .ELR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_ELR_EL2 : .bBitVec_64 .ELR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_ELR_EL3 : .bBitVec_64 .ELR_EL3 ∈ direct := inGroup0 (by decide)
theorem named_GCSCRE0_EL1 : .bBitVec_64 .GCSCRE0_EL1 ∈ direct := inGroup0 (by decide)
theorem named_GCSCR_EL1 : .bBitVec_64 .GCSCR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_GCSCR_EL2 : .bBitVec_64 .GCSCR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_GCSCR_EL3 : .bBitVec_64 .GCSCR_EL3 ∈ direct := inGroup0 (by decide)
theorem named_GCSPR_EL0 : .bBitVec_64 .GCSPR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_GCSPR_EL1 : .bBitVec_64 .GCSPR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_GCSPR_EL2 : .bBitVec_64 .GCSPR_EL2 ∈ direct := inGroup0 (by decide)

private theorem inGroup1 {l : Loc} (h : l ∈ group1) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _
       (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))
theorem named_GCSPR_EL3 : .bBitVec_64 .GCSPR_EL3 ∈ direct := inGroup1 (by decide)
theorem named_GPCCR_EL3 : .bBitVec_64 .GPCCR_EL3 ∈ direct := inGroup1 (by decide)
theorem named_GPTBR_EL3 : .bBitVec_64 .GPTBR_EL3 ∈ direct := inGroup1 (by decide)
theorem named_HCRX_EL2 : .bBitVec_64 .HCRX_EL2 ∈ direct := inGroup1 (by decide)
theorem named_HCR_EL2 : .bBitVec_64 .HCR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_HFGITR_EL2 : .bBitVec_64 .HFGITR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_HTTBR : .bBitVec_64 .HTTBR ∈ direct := inGroup1 (by decide)
theorem named_MAIR2_EL1 : .bBitVec_64 .MAIR2_EL1 ∈ direct := inGroup1 (by decide)
theorem named_MAIR2_EL2 : .bBitVec_64 .MAIR2_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MAIR2_EL3 : .bBitVec_64 .MAIR2_EL3 ∈ direct := inGroup1 (by decide)
theorem named_MAIR_EL1 : .bBitVec_64 .MAIR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_MAIR_EL2 : .bBitVec_64 .MAIR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MAIR_EL3 : .bBitVec_64 .MAIR_EL3 ∈ direct := inGroup1 (by decide)
theorem named_MDCCSR_EL0 : .bBitVec_64 .MDCCSR_EL0 ∈ direct := inGroup1 (by decide)
theorem named_MDCR_EL2 : .bBitVec_64 .MDCR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MDCR_EL3 : .bBitVec_64 .MDCR_EL3 ∈ direct := inGroup1 (by decide)
theorem named_MECID_A0_EL2 : .bBitVec_64 .MECID_A0_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MECID_A1_EL2 : .bBitVec_64 .MECID_A1_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MECID_P0_EL2 : .bBitVec_64 .MECID_P0_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MECID_P1_EL2 : .bBitVec_64 .MECID_P1_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MECID_RL_A_EL3 : .bBitVec_64 .MECID_RL_A_EL3 ∈ direct := inGroup1 (by decide)
theorem named_MPAM0_EL1 : .bBitVec_64 .MPAM0_EL1 ∈ direct := inGroup1 (by decide)
theorem named_MPAM2_EL2 : .bBitVec_64 .MPAM2_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MPAMHCR_EL2 : .bBitVec_64 .MPAMHCR_EL2 ∈ direct := inGroup1 (by decide)

private theorem inGroup2 {l : Loc} (h : l ∈ group2) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
theorem named_MPAMIDR_EL1 : .bBitVec_64 .MPAMIDR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_MPAMSM_EL1 : .bBitVec_64 .MPAMSM_EL1 ∈ direct := inGroup2 (by decide)
theorem named_MPAMVPM0_EL2 : .bBitVec_64 .MPAMVPM0_EL2 ∈ direct := inGroup2 (by decide)
theorem named_MPAMVPM1_EL2 : .bBitVec_64 .MPAMVPM1_EL2 ∈ direct := inGroup2 (by decide)
theorem named_MPAMVPM2_EL2 : .bBitVec_64 .MPAMVPM2_EL2 ∈ direct := inGroup2 (by decide)
theorem named_MPAMVPM3_EL2 : .bBitVec_64 .MPAMVPM3_EL2 ∈ direct := inGroup2 (by decide)
theorem named_MPAMVPM4_EL2 : .bBitVec_64 .MPAMVPM4_EL2 ∈ direct := inGroup2 (by decide)
theorem named_MPAMVPM5_EL2 : .bBitVec_64 .MPAMVPM5_EL2 ∈ direct := inGroup2 (by decide)
theorem named_MPAMVPM6_EL2 : .bBitVec_64 .MPAMVPM6_EL2 ∈ direct := inGroup2 (by decide)
theorem named_MPAMVPM7_EL2 : .bBitVec_64 .MPAMVPM7_EL2 ∈ direct := inGroup2 (by decide)
theorem named_MPAMVPMV_EL2 : .bBitVec_64 .MPAMVPMV_EL2 ∈ direct := inGroup2 (by decide)
theorem named_NMRR_S : .bBitVec_32 .NMRR_S ∈ direct := inGroup2 (by decide)
theorem named_NUM_BREAKPOINTS : .bInt .NUM_BREAKPOINTS ∈ direct := inGroup2 (by decide)
theorem named_NUM_WATCHPOINTS : .bInt .NUM_WATCHPOINTS ∈ direct := inGroup2 (by decide)
theorem named_PAR_NS : .bBitVec_64 .PAR_NS ∈ direct := inGroup2 (by decide)
theorem named_PAR_S : .bBitVec_64 .PAR_S ∈ direct := inGroup2 (by decide)
theorem named_PIRE0_EL1 : .bBitVec_64 .PIRE0_EL1 ∈ direct := inGroup2 (by decide)
theorem named_PIRE0_EL2 : .bBitVec_64 .PIRE0_EL2 ∈ direct := inGroup2 (by decide)
theorem named_PIR_EL1 : .bBitVec_64 .PIR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_PIR_EL2 : .bBitVec_64 .PIR_EL2 ∈ direct := inGroup2 (by decide)
theorem named_PIR_EL3 : .bBitVec_64 .PIR_EL3 ∈ direct := inGroup2 (by decide)
theorem named_PMBLIMITR_EL1 : .bBitVec_64 .PMBLIMITR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_PMBSR_EL1 : .bBitVec_64 .PMBSR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_PMSCR_EL1 : .bBitVec_64 .PMSCR_EL1 ∈ direct := inGroup2 (by decide)

private theorem inGroup3 {l : Loc} (h : l ∈ group3) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _
     (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
theorem named_PMSCR_EL2 : .bBitVec_64 .PMSCR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_POR_EL0 : .bBitVec_64 .POR_EL0 ∈ direct := inGroup3 (by decide)
theorem named_POR_EL1 : .bBitVec_64 .POR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_POR_EL2 : .bBitVec_64 .POR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_POR_EL3 : .bBitVec_64 .POR_EL3 ∈ direct := inGroup3 (by decide)
theorem named_PRRR_S : .bBitVec_32 .PRRR_S ∈ direct := inGroup3 (by decide)
theorem named_PhysicalCount : .field .PhysicalCount ∈ direct := inGroup3 (by decide)
theorem named_Records_INF : .bVector_BitVec_64_64 .Records_INF ∈ direct := inGroup3 (by decide)
theorem named_Records_SRC : .bVector_BitVec_64_64 .Records_SRC ∈ direct := inGroup3 (by decide)
theorem named_Records_TGT : .bVector_BitVec_64_64 .Records_TGT ∈ direct := inGroup3 (by decide)
theorem named_S2PIR_EL2 : .bBitVec_64 .S2PIR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_S2POR_EL1 : .bBitVec_64 .S2POR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_SCR : .bBitVec_32 .SCR ∈ direct := inGroup3 (by decide)
theorem named_SCR_EL3 : .bBitVec_64 .SCR_EL3 ∈ direct := inGroup3 (by decide)
theorem named_SCTLR2_EL2 : .bBitVec_64 .SCTLR2_EL2 ∈ direct := inGroup3 (by decide)
theorem named_SCTLR2_EL3 : .bBitVec_64 .SCTLR2_EL3 ∈ direct := inGroup3 (by decide)
theorem named_SCTLR_EL1 : .bBitVec_64 .SCTLR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_SCTLR_EL2 : .bBitVec_64 .SCTLR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_SCTLR_EL3 : .bBitVec_64 .SCTLR_EL3 ∈ direct := inGroup3 (by decide)
theorem named_SCTLR_S : .bBitVec_32 .SCTLR_S ∈ direct := inGroup3 (by decide)
theorem named_SMCR_EL1 : .bBitVec_64 .SMCR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_SMCR_EL2 : .bBitVec_64 .SMCR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_SMCR_EL3 : .bBitVec_64 .SMCR_EL3 ∈ direct := inGroup3 (by decide)
theorem named_SPESampleAddress : .bVector_BitVec_64_32 .SPESampleAddress ∈ direct :=
  inGroup3 (by decide)

private theorem inGroup4 {l : Loc} (h : l ∈ group4) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem named_SPESampleAddressValid : .bVector_Bool_32 .SPESampleAddressValid ∈ direct :=
  inGroup4 (by decide)
theorem named_SPESampleInFlight : .bBool .SPESampleInFlight ∈ direct := inGroup4 (by decide)
theorem named_SPESampleSubclass : .bBitVec_8 .SPESampleSubclass ∈ direct := inGroup4 (by decide)
theorem named_SPESampleSubclassValid : .bBool .SPESampleSubclassValid ∈ direct :=
  inGroup4 (by decide)
theorem named_SPSR_EL1 : .bBitVec_64 .SPSR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_SPSR_EL2 : .bBitVec_64 .SPSR_EL2 ∈ direct := inGroup4 (by decide)
theorem named_SPSR_EL3 : .bBitVec_64 .SPSR_EL3 ∈ direct := inGroup4 (by decide)
theorem named_SPSR_abt : .bBitVec_64 .SPSR_abt ∈ direct := inGroup4 (by decide)
theorem named_SPSR_fiq : .bBitVec_64 .SPSR_fiq ∈ direct := inGroup4 (by decide)
theorem named_SPSR_irq : .bBitVec_64 .SPSR_irq ∈ direct := inGroup4 (by decide)
theorem named_SPSR_mon : .bBitVec_32 .SPSR_mon ∈ direct := inGroup4 (by decide)
theorem named_SPSR_und : .bBitVec_64 .SPSR_und ∈ direct := inGroup4 (by decide)
theorem named_TCR2_EL1 : .bBitVec_64 .TCR2_EL1 ∈ direct := inGroup4 (by decide)
theorem named_TCR2_EL2 : .bBitVec_64 .TCR2_EL2 ∈ direct := inGroup4 (by decide)
theorem named_TCR_EL1 : .bBitVec_64 .TCR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_TCR_EL2 : .bBitVec_64 .TCR_EL2 ∈ direct := inGroup4 (by decide)
theorem named_TCR_EL3 : .bBitVec_64 .TCR_EL3 ∈ direct := inGroup4 (by decide)
theorem named_TFSRE0_EL1 : .bBitVec_64 .TFSRE0_EL1 ∈ direct := inGroup4 (by decide)
theorem named_TFSR_EL1 : .bBitVec_64 .TFSR_EL1 ∈ direct := inGroup4 (by decide)
theorem named_TFSR_EL2 : .bBitVec_64 .TFSR_EL2 ∈ direct := inGroup4 (by decide)
theorem named_TFSR_EL3 : .bBitVec_64 .TFSR_EL3 ∈ direct := inGroup4 (by decide)
theorem named_TSTATE : .field .TSTATE ∈ direct := inGroup4 (by decide)
theorem named_TTBCR2_S : .bBitVec_32 .TTBCR2_S ∈ direct := inGroup4 (by decide)
theorem named_TTBCR_S : .bBitVec_32 .TTBCR_S ∈ direct := inGroup4 (by decide)

private theorem inGroup5 {l : Loc} (h : l ∈ group5) : l ∈ direct :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem named_TTBR0_EL3 : .bBitVec_64 .TTBR0_EL3 ∈ direct := inGroup5 (by decide)
theorem named_TTBR0_NS : .bBitVec_64 .TTBR0_NS ∈ direct := inGroup5 (by decide)
theorem named_TTBR0_S : .bBitVec_64 .TTBR0_S ∈ direct := inGroup5 (by decide)
theorem named_TTBR1_EL2 : .bBitVec_128 .TTBR1_EL2 ∈ direct := inGroup5 (by decide)
theorem named_TTBR1_NS : .bBitVec_64 .TTBR1_NS ∈ direct := inGroup5 (by decide)
theorem named_TTBR1_S : .bBitVec_64 .TTBR1_S ∈ direct := inGroup5 (by decide)
theorem named_VMECID_A_EL2 : .bBitVec_64 .VMECID_A_EL2 ∈ direct := inGroup5 (by decide)
theorem named_VMECID_P_EL2 : .bBitVec_64 .VMECID_P_EL2 ∈ direct := inGroup5 (by decide)
theorem named_VSTCR_EL2 : .bBitVec_64 .VSTCR_EL2 ∈ direct := inGroup5 (by decide)
theorem named_VSTTBR_EL2 : .bBitVec_64 .VSTTBR_EL2 ∈ direct := inGroup5 (by decide)
theorem named_VTCR_EL2 : .bBitVec_64 .VTCR_EL2 ∈ direct := inGroup5 (by decide)
theorem named_VTTBR : .bBitVec_64 .VTTBR ∈ direct := inGroup5 (by decide)
theorem named_ZCR_EL1 : .bBitVec_64 .ZCR_EL1 ∈ direct := inGroup5 (by decide)
theorem named_ZCR_EL2 : .bBitVec_64 .ZCR_EL2 ∈ direct := inGroup5 (by decide)
theorem named_ZCR_EL3 : .bBitVec_64 .ZCR_EL3 ∈ direct := inGroup5 (by decide)
theorem named__CONTEXTIDR_NS : .bBitVec_32 ._CONTEXTIDR_NS ∈ direct := inGroup5 (by decide)
theorem named__CPACR : .bBitVec_32 ._CPACR ∈ direct := inGroup5 (by decide)
theorem named__DACR_NS : .bBitVec_32 ._DACR_NS ∈ direct := inGroup5 (by decide)
theorem named__EDSCR : .bBitVec_32 ._EDSCR ∈ direct := inGroup5 (by decide)
theorem named__HCPTR : .bBitVec_32 ._HCPTR ∈ direct := inGroup5 (by decide)
theorem named__HCR : .bBitVec_32 ._HCR ∈ direct := inGroup5 (by decide)
theorem named__HCR2 : .bBitVec_32 ._HCR2 ∈ direct := inGroup5 (by decide)
theorem named__HMAIR0 : .bBitVec_32 ._HMAIR0 ∈ direct := inGroup5 (by decide)
theorem named__HMAIR1 : .bBitVec_32 ._HMAIR1 ∈ direct := inGroup5 (by decide)

private theorem inGroup6 {l : Loc} (h : l ∈ group6) : l ∈ direct :=
  List.mem_append_left _ (List.mem_append_right _ h)
theorem named__HSCTLR : .bBitVec_32 ._HSCTLR ∈ direct := inGroup6 (by decide)
theorem named__HTCR : .bBitVec_32 ._HTCR ∈ direct := inGroup6 (by decide)
theorem named__MAIR0_NS : .bBitVec_32 ._MAIR0_NS ∈ direct := inGroup6 (by decide)
theorem named__MAIR0_S : .bBitVec_32 ._MAIR0_S ∈ direct := inGroup6 (by decide)
theorem named__MAIR1_NS : .bBitVec_32 ._MAIR1_NS ∈ direct := inGroup6 (by decide)
theorem named__MAIR1_S : .bBitVec_32 ._MAIR1_S ∈ direct := inGroup6 (by decide)
theorem named__MPAM1_EL1 : .bBitVec_64 ._MPAM1_EL1 ∈ direct := inGroup6 (by decide)
theorem named__MPAM3_EL3 : .bBitVec_64 ._MPAM3_EL3 ∈ direct := inGroup6 (by decide)
theorem named__NMRR_NS : .bBitVec_32 ._NMRR_NS ∈ direct := inGroup6 (by decide)
theorem named__PAR_EL1 : .bBitVec_128 ._PAR_EL1 ∈ direct := inGroup6 (by decide)
theorem named__PC : .field ._PC ∈ direct := inGroup6 (by decide)
theorem named__PRRR_NS : .bBitVec_32 ._PRRR_NS ∈ direct := inGroup6 (by decide)
theorem named__SCTLR_NS : .bBitVec_32 ._SCTLR_NS ∈ direct := inGroup6 (by decide)
theorem named__SPSR_hyp : .bBitVec_32 ._SPSR_hyp ∈ direct := inGroup6 (by decide)
theorem named__SPSR_svc : .bBitVec_32 ._SPSR_svc ∈ direct := inGroup6 (by decide)
theorem named__TTBCR2_NS : .bBitVec_32 ._TTBCR2_NS ∈ direct := inGroup6 (by decide)
theorem named__TTBCR_NS : .bBitVec_32 ._TTBCR_NS ∈ direct := inGroup6 (by decide)
theorem named__TTBR0_EL1 : .bBitVec_128 ._TTBR0_EL1 ∈ direct := inGroup6 (by decide)
theorem named__TTBR0_EL2 : .bBitVec_128 ._TTBR0_EL2 ∈ direct := inGroup6 (by decide)
theorem named__TTBR1_EL1 : .bBitVec_128 ._TTBR1_EL1 ∈ direct := inGroup6 (by decide)
theorem named__VTCR : .bBitVec_32 ._VTCR ∈ direct := inGroup6 (by decide)
theorem named__VTTBR_EL2 : .bBitVec_128 ._VTTBR_EL2 ∈ direct := inGroup6 (by decide)
theorem named___ThisInstr : .bBitVec_32 .__ThisInstr ∈ direct := inGroup6 (by decide)
theorem named___max_implemented_smeveclen : .bInt .__max_implemented_smeveclen ∈ direct :=
  inGroup6 (by decide)

private theorem inGroup7 {l : Loc} (h : l ∈ group7) : l ∈ direct := List.mem_append_right _ h
theorem named___max_implemented_sveveclen : .bInt .__max_implemented_sveveclen ∈ direct :=
  inGroup7 (by decide)
theorem named___num_ctx_breakpoints : .bInt .__num_ctx_breakpoints ∈ direct := inGroup7 (by decide)
theorem named___tlb_enabled : .bBool .__tlb_enabled ∈ direct := inGroup7 (by decide)

elab "system_instr_member" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some loc := target.getAppArgs.find? (fun x =>
      x.getAppNumArgs == 1 && x.getAppFn.constName?.any (fun n => (`IsaWitness.Std.Loc).isPrefixOf
                                                         n)) |
    throwError "No literal typed location"
  let some key := loc.getAppArgs.back?.bind Expr.constName? | throwError "No literal register key"
  let lemma := Name.str `IsaWitness.Std.UserView.ConcreteSystemInstrScope
      ("named_" ++ key.getString!)
  unless (← getEnv).contains lemma do throwError "Register key is outside this direct scope: {key}"
  let proof ← mkAppM ``ConcreteSystemAgreement.directIn #[mkConst lemma]
  goal.assign proof

end
end IsaWitness.Std.UserView.ConcreteSystemInstrScope
