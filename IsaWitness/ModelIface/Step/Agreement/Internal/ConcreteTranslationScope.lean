/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionAbortAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryDescriptorAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
namespace IsaWitness.Std.UserView.ConcreteTranslationScope

open ArmFull IsaWitness.Std

/-- The typed scope of the model translation and its called operations. -/
@[expose] public def reads : List Loc :=
  (ExceptionAbortAgreement.reads ++ ConcreteMemoryDescriptorAgreement.reads) ++
  [.bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1, .bInt .__supported_pa_size,
   .bInt .__block_bbm_implemented,
   .bBool .__apply_effective_shareability, .bBitVec_64 .CONTEXTIDR_EL1, .bBitVec_64 .CONTEXTIDR_EL2,
       .bVector_BitVec_64_64 .DBGBCR_EL1,
   .bVector_BitVec_64_64 .DBGBVR_EL1, .bSignal .DBGEN, .bBitVec_64 .DBGPRCR_EL1,
       .bVector_BitVec_64_64 .DBGWCR_EL1,
   .bVector_BitVec_64_64 .DBGWVR_EL1, .bBitVec_64 .GPCCR_EL3, .bBitVec_64 .GPTBR_EL3, .bBitVec_64
       .HCRX_EL2,
   .bBitVec_64 .HTTBR, .bBitVec_64 .MAIR2_EL1, .bBitVec_64 .MAIR2_EL2, .bBitVec_64 .MAIR2_EL3,
   .bBitVec_64 .MAIR_EL1, .bBitVec_64 .MAIR_EL2, .bBitVec_64 .MAIR_EL3, .bBitVec_64 .MDCCSR_EL0,
   .bBitVec_64 .MDCR_EL2, .bBitVec_64 .MDCR_EL3, .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .MECID_A0_EL2,
   .bBitVec_64 .MECID_A1_EL2, .bBitVec_64 .MECID_P0_EL2, .bBitVec_64 .MECID_P1_EL2, .bBitVec_64
       .MECID_RL_A_EL3,
   .bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS, .bBitVec_64 .OSDLR_EL1, .bBitVec_64 .OSLSR_EL1,
   .bBitVec_64 .PIRE0_EL1, .bBitVec_64 .PIRE0_EL2, .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIR_EL2,
   .bBitVec_64 .PIR_EL3, .bBitVec_64 .POR_EL0, .bBitVec_64 .POR_EL1, .bBitVec_64 .POR_EL2,
   .bBitVec_64 .POR_EL3, .bSignal .RLPIDEN, .bSignal .RTPIDEN, .bBitVec_64 .S2PIR_EL2,
   .bBitVec_64 .S2POR_EL1, .bBitVec_64 .SCTLR2_EL2, .bBitVec_64 .SCTLR2_EL3, .bBitVec_64 .SCTLR_EL1,
   .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .SDER32_EL2, .bVector_Bool_32
       .SPESampleCounterPending,
   .bVector_Bool_32 .SPESampleCounterValid, .bBool .SPESampleInFlight, .bSignal .SPIDEN, .bBitVec_64
       .TCR2_EL1,
   .bBitVec_64 .TCR2_EL2, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3,
   .bBitVec_64 .TTBR0_EL3, .bBitVec_64 .TTBR0_NS, .bBitVec_64 .TTBR0_S, .bBitVec_128 .TTBR1_EL2,
   .bBitVec_64 .TTBR1_NS, .bBitVec_64 .TTBR1_S, .bBitVec_64 .VMECID_A_EL2, .bBitVec_64
       .VMECID_P_EL2,
   .bBitVec_64 .VSTCR_EL2, .bBitVec_64 .VSTTBR_EL2, .bBitVec_64 .VTCR_EL2, .bBitVec_64 .VTTBR,
   .bBitVec_32 ._DBGOSDLR, .bBitVec_32 ._DBGPRCR, .bBitVec_32 ._EDSCR, .bBitVec_32 ._EDSCR2,
   .field ._PC, .bBitVec_64 ._SDER32_EL3, .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR0_EL2,
   .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._VTTBR_EL2, .bInt .__num_ctx_breakpoints, .bBool
       .__tlb_enabled]

end IsaWitness.Std.UserView.ConcreteTranslationScope
