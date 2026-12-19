/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Oracle.Defs

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-! ## Explicit finite register membership predicates for `WalkRegsEq` -/

def inWalkBank64 : Bank_BitVec_64 → Bool
  | .HCR_EL2 | .SCR_EL3 | .TCR_EL1 | .TCR_EL2 | .TCR2_EL1 | .TCR2_EL2
  | .SCTLR_EL1 | .SCTLR_EL2 | .SCTLR2_EL1 | .SCTLR2_EL2
  | .MAIR_EL1 | .MAIR_EL2 | .PIR_EL1 | .PIRE0_EL1 | .PIR_EL2 | .PIRE0_EL2
  | .ID_AA64MMFR0_EL1 | .ID_AA64MMFR1_EL1 | .ID_AA64MMFR2_EL1 | .ID_AA64MMFR3_EL1
  | .TTBR0_NS | .TTBR1_NS | .TTBR0_S | .TTBR1_S
  | .HCRX_EL2 | .MAIR2_EL1 | .MAIR2_EL2
  | .TCR_EL3 | .SCTLR_EL3 | .MAIR_EL3 | .TTBR0_EL3 | .HTTBR | .VTCR_EL2 | .VTTBR
  | .MDSCR_EL1 | .MDCCSR_EL0
  | .MPAM0_EL1 | ._MPAM1_EL1 | .MPAM2_EL2 | ._MPAM3_EL3 | .MPAMHCR_EL2 | .MPAMIDR_EL1
  | .MPAMSM_EL1 | .MPAMVPM0_EL2 | .MPAMVPM1_EL2 | .MPAMVPM2_EL2 | .MPAMVPM3_EL2
  | .MPAMVPM4_EL2 | .MPAMVPM5_EL2 | .MPAMVPM6_EL2 | .MPAMVPM7_EL2
  | .MPAMVPMV_EL2
  | .MECID_P0_EL2 | .MECID_P1_EL2 | .VMECID_P_EL2
  | .MECID_A0_EL2 | .MECID_A1_EL2 | .VMECID_A_EL2 | .MECID_RL_A_EL3
  | .MAIR2_EL3 | .PIR_EL3 | .SCTLR2_EL3
  | .POR_EL0 | .POR_EL1 | .POR_EL2 | .POR_EL3
  | .OSLSR_EL1 | .OSDLR_EL1 | .MDCR_EL2 | .MDCR_EL3
  | ._SDER32_EL3 | .SDER32_EL2 | .DBGPRCR_EL1 => true
  | _ => false

def inWalkBank128 : Bank_BitVec_128 → Bool
  | ._TTBR0_EL1 | ._TTBR1_EL1 | ._TTBR0_EL2 | .TTBR1_EL2 | ._VTTBR_EL2 => true
  | _ => false

def inWalkBank32 : Bank_BitVec_32 → Bool
  | .NSACR | ._HCR | .SCR | ._EDSCR | ._DBGPRCR | ._DBGOSDLR | .GICC_CTLR => true
  | _ => false

def inWalkBank2 : Bank_BitVec_2 → Bool
  | .__impdef_TG0 | .__impdef_TG1 => true
  | _ => false

def inWalkBankInt : Bank_Int → Bool
  | .__supported_pa_size | .__block_bbm_implemented | .SEE => true
  | _ => false

def inWalkBankBool : Bank_Bool → Bool
  | .__tlb_enabled | .InGuardedPage | .SPESampleInFlight | .__apply_effective_shareability => true
  | _ => false

def inWalkBankVecBool32 : Bank_Vector_Bool_32 → Bool
  | .SPESampleCounterPending | .SPESampleCounterValid => true
  | _ => false

def inWalkBankOptIrq : Bank_Option_InterruptID → Bool
  | .__GIC_Active | .__GIC_Pending => true

def inWalkBankSignal : Bank_Signal → Bool
  | .DBGEN | .SPIDEN | .RLPIDEN | .RTPIDEN => true
  | _ => false

/-- Finite register-agreement relation for `AArch64_TranslateAddress` single-run congruence. -/
structure WalkRegsEq (r1 r2 : Regs) : Prop where
  pstate : publicPstate r1.PSTATE = publicPstate r2.PSTATE
  feat : r1.FeatureImpl = r2.FeatureImpl
  variant : r1.VariantImplemented = r2.VariantImplemented
  tstate : r1.TSTATE = r2.TSTATE
  b64 : ∀ reg, inWalkBank64 reg = true → r1.bank_BitVec_64 reg = r2.bank_BitVec_64 reg
  b128 : ∀ reg, inWalkBank128 reg = true → r1.bank_BitVec_128 reg = r2.bank_BitVec_128 reg
  b32 : ∀ reg, inWalkBank32 reg = true → r1.bank_BitVec_32 reg = r2.bank_BitVec_32 reg
  b2 : ∀ reg, inWalkBank2 reg = true → r1.bank_BitVec_2 reg = r2.bank_BitVec_2 reg
  bInt : ∀ reg, inWalkBankInt reg = true → r1.bank_Int reg = r2.bank_Int reg
  bBool : ∀ reg, inWalkBankBool reg = true → r1.bank_Bool reg = r2.bank_Bool reg
  bVecBool32 : ∀ reg, inWalkBankVecBool32 reg = true →
    r1.bank_Vector_Bool_32 reg = r2.bank_Vector_Bool_32 reg
  bOptIrq : ∀ reg, inWalkBankOptIrq reg = true →
    r1.bank_Option_InterruptID reg = r2.bank_Option_InterruptID reg
  bSignal : ∀ reg, inWalkBankSignal reg = true → r1.bank_Signal reg = r2.bank_Signal reg

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
