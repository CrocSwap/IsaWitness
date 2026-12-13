/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemAuxScope
open IsaWitness.Std IsaWitness.Std.UserView
open Lean Elab Tactic Meta
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
public section

def group0 : List Loc :=
  [.bBitVec_64 .BRBIDR0_EL1,
   .bBitVec_64 .CPACR_EL1,
   .bBitVec_64 .CPTR_EL2,
   .bBitVec_64 .CPTR_EL3,
   .bSignal .DBGEN,
   .bBitVec_64 .DBGPRCR_EL1,
   .bBitVec_64 .DISR_EL1,
   .bBitVec_64 .DLR_EL0,
   .bBitVec_64 .DSPSR_EL0,
   .bBitVec_64 .ELR_EL2,
   .bBitVec_64 .ESR_EL1,
   .bBitVec_1 .EventRegister,
   .bBitVec_64 .GCSCRE0_EL1,
   .bBitVec_64 .GCSCR_EL1,
   .bBitVec_64 .GCSCR_EL2,
   .bBitVec_64 .GCSCR_EL3,
   .bBitVec_64 .HCRX_EL2,
   .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .HPFAR_EL2,
   .bBitVec_64 .HTTBR,
   .bBitVec_64 .IFSR32_EL2,
   .bBitVec_64 .MAIR2_EL1,
   .bBitVec_64 .MAIR2_EL2,
   .bBitVec_64 .MAIR2_EL3]

def group1 : List Loc :=
  [.bBitVec_64 .MAIR_EL1,
   .bBitVec_64 .MAIR_EL2,
   .bBitVec_64 .MAIR_EL3,
   .bBitVec_64 .MDCCSR_EL0,
   .bBitVec_64 .MDCR_EL2,
   .bBitVec_64 .MDCR_EL3,
   .bBitVec_32 .NSACR,
   .bInt .NUM_BREAKPOINTS,
   .bInt .NUM_WATCHPOINTS,
   .bBitVec_64 .OSDLR_EL1,
   .bBitVec_64 .OSECCR_EL1,
   .bBitVec_64 .PIRE0_EL1,
   .bBitVec_64 .PIRE0_EL2,
   .bBitVec_64 .PIR_EL1,
   .bBitVec_64 .PIR_EL2,
   .bBitVec_64 .PIR_EL3,
   .bBitVec_64 .PMBLIMITR_EL1,
   .bBitVec_64 .PMBSR_EL1,
   .bBitVec_64 .PMSCR_EL1,
   .bBitVec_64 .PMSCR_EL2,
   .field .PhysicalCount,
   .bSignal .RLPIDEN,
   .bSignal .RTPIDEN,
   .bVector_BitVec_64_64 .Records_INF]

def group2 : List Loc :=
  [.bVector_BitVec_64_64 .Records_SRC,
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
   .bBitVec_64 .SMCR_EL1,
   .bBitVec_64 .SMCR_EL2,
   .bBitVec_64 .SMCR_EL3,
   .bSignal .SPIDEN,
   .bBitVec_64 .SPSR_EL1,
   .bBitVec_64 .SPSR_EL2,
   .bBitVec_64 .TCR2_EL1,
   .bBitVec_64 .TCR2_EL2,
   .bBitVec_64 .TCR_EL1,
   .bBitVec_64 .TCR_EL2,
   .bBitVec_64 .TCR_EL3,
   .bBitVec_32 .TTBCR_S,
   .bBitVec_64 .TTBR0_EL3]

def group3 : List Loc :=
  [.bBitVec_64 .TTBR0_NS,
   .bBitVec_64 .TTBR0_S,
   .bBitVec_128 .TTBR1_EL2,
   .bBitVec_64 .TTBR1_NS,
   .bBitVec_64 .TTBR1_S,
   .bBitVec_64 .VBAR_EL1,
   .bBitVec_64 .VBAR_EL2,
   .bBitVec_32 .VBAR_S,
   .bBitVec_64 .VDISR_EL2,
   .bBitVec_64 .VSESR_EL2,
   .bBitVec_64 .ZCR_EL1,
   .bBitVec_64 .ZCR_EL2,
   .bBitVec_64 .ZCR_EL3,
   .bBitVec_32 ._CPACR,
   .bBitVec_32 ._DBGOSDLR,
   .bBitVec_32 ._DBGPRCR,
   .bBitVec_32 ._DormantCtlReg,
   .bBitVec_32 ._EDECCR,
   .bBitVec_32 ._EDSCR,
   .bBitVec_32 ._HCPTR,
   .bBitVec_32 ._HCR,
   .bBitVec_32 ._HPFAR,
   .bBitVec_32 ._HSCTLR,
   .bBitVec_32 ._HVBAR]

def group4 : List Loc :=
  [.field ._PC,
   .bBitVec_32 ._SCTLR_NS,
   .bBitVec_32 ._SPSR_hyp,
   .bBitVec_32 ._SPSR_svc,
   .bBitVec_32 ._TTBCR_NS,
   .bBitVec_128 ._TTBR0_EL1,
   .bBitVec_128 ._TTBR0_EL2,
   .bBitVec_128 ._TTBR1_EL1,
   .bBitVec_32 ._VBAR_NS,
   .bBitVec_32 ._VDFSR,
   .field ._ZA,
   .bOption_InterruptID .__GIC_Pending,
   .bBitVec_32 .__ThisInstr,
   .bInt .__max_implemented_smeveclen,
   .bInt .__max_implemented_sveveclen,
   .bInt .__num_ctx_breakpoints]

@[expose] def direct : List Loc :=
  group0 ++ group1 ++ group2 ++ group3 ++ group4

private theorem inGroup0 {l : Loc} (h : l ∈ group0) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (h))))
theorem named_BRBIDR0_EL1 : .bBitVec_64 .BRBIDR0_EL1 ∈ direct := inGroup0 (by decide)
theorem named_CPACR_EL1 : .bBitVec_64 .CPACR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_CPTR_EL2 : .bBitVec_64 .CPTR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_CPTR_EL3 : .bBitVec_64 .CPTR_EL3 ∈ direct := inGroup0 (by decide)
theorem named_DBGEN : .bSignal .DBGEN ∈ direct := inGroup0 (by decide)
theorem named_DBGPRCR_EL1 : .bBitVec_64 .DBGPRCR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_DISR_EL1 : .bBitVec_64 .DISR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_DLR_EL0 : .bBitVec_64 .DLR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_DSPSR_EL0 : .bBitVec_64 .DSPSR_EL0 ∈ direct := inGroup0 (by decide)
theorem named_ELR_EL2 : .bBitVec_64 .ELR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_ESR_EL1 : .bBitVec_64 .ESR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_EventRegister : .bBitVec_1 .EventRegister ∈ direct := inGroup0 (by decide)
theorem named_GCSCRE0_EL1 : .bBitVec_64 .GCSCRE0_EL1 ∈ direct := inGroup0 (by decide)
theorem named_GCSCR_EL1 : .bBitVec_64 .GCSCR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_GCSCR_EL2 : .bBitVec_64 .GCSCR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_GCSCR_EL3 : .bBitVec_64 .GCSCR_EL3 ∈ direct := inGroup0 (by decide)
theorem named_HCRX_EL2 : .bBitVec_64 .HCRX_EL2 ∈ direct := inGroup0 (by decide)
theorem named_HCR_EL2 : .bBitVec_64 .HCR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_HPFAR_EL2 : .bBitVec_64 .HPFAR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_HTTBR : .bBitVec_64 .HTTBR ∈ direct := inGroup0 (by decide)
theorem named_IFSR32_EL2 : .bBitVec_64 .IFSR32_EL2 ∈ direct := inGroup0 (by decide)
theorem named_MAIR2_EL1 : .bBitVec_64 .MAIR2_EL1 ∈ direct := inGroup0 (by decide)
theorem named_MAIR2_EL2 : .bBitVec_64 .MAIR2_EL2 ∈ direct := inGroup0 (by decide)
theorem named_MAIR2_EL3 : .bBitVec_64 .MAIR2_EL3 ∈ direct := inGroup0 (by decide)

private theorem inGroup1 {l : Loc} (h : l ∈ group1) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem named_MAIR_EL1 : .bBitVec_64 .MAIR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_MAIR_EL2 : .bBitVec_64 .MAIR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MAIR_EL3 : .bBitVec_64 .MAIR_EL3 ∈ direct := inGroup1 (by decide)
theorem named_MDCCSR_EL0 : .bBitVec_64 .MDCCSR_EL0 ∈ direct := inGroup1 (by decide)
theorem named_MDCR_EL2 : .bBitVec_64 .MDCR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_MDCR_EL3 : .bBitVec_64 .MDCR_EL3 ∈ direct := inGroup1 (by decide)
theorem named_NSACR : .bBitVec_32 .NSACR ∈ direct := inGroup1 (by decide)
theorem named_NUM_BREAKPOINTS : .bInt .NUM_BREAKPOINTS ∈ direct := inGroup1 (by decide)
theorem named_NUM_WATCHPOINTS : .bInt .NUM_WATCHPOINTS ∈ direct := inGroup1 (by decide)
theorem named_OSDLR_EL1 : .bBitVec_64 .OSDLR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_OSECCR_EL1 : .bBitVec_64 .OSECCR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_PIRE0_EL1 : .bBitVec_64 .PIRE0_EL1 ∈ direct := inGroup1 (by decide)
theorem named_PIRE0_EL2 : .bBitVec_64 .PIRE0_EL2 ∈ direct := inGroup1 (by decide)
theorem named_PIR_EL1 : .bBitVec_64 .PIR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_PIR_EL2 : .bBitVec_64 .PIR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_PIR_EL3 : .bBitVec_64 .PIR_EL3 ∈ direct := inGroup1 (by decide)
theorem named_PMBLIMITR_EL1 : .bBitVec_64 .PMBLIMITR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_PMBSR_EL1 : .bBitVec_64 .PMBSR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_PMSCR_EL1 : .bBitVec_64 .PMSCR_EL1 ∈ direct := inGroup1 (by decide)
theorem named_PMSCR_EL2 : .bBitVec_64 .PMSCR_EL2 ∈ direct := inGroup1 (by decide)
theorem named_PhysicalCount : .field .PhysicalCount ∈ direct := inGroup1 (by decide)
theorem named_RLPIDEN : .bSignal .RLPIDEN ∈ direct := inGroup1 (by decide)
theorem named_RTPIDEN : .bSignal .RTPIDEN ∈ direct := inGroup1 (by decide)
theorem named_Records_INF : .bVector_BitVec_64_64 .Records_INF ∈ direct := inGroup1 (by decide)

private theorem inGroup2 {l : Loc} (h : l ∈ group2) : l ∈ direct := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h))
theorem named_Records_SRC : .bVector_BitVec_64_64 .Records_SRC ∈ direct := inGroup2 (by decide)
theorem named_Records_TGT : .bVector_BitVec_64_64 .Records_TGT ∈ direct := inGroup2 (by decide)
theorem named_SCR : .bBitVec_32 .SCR ∈ direct := inGroup2 (by decide)
theorem named_SCR_EL3 : .bBitVec_64 .SCR_EL3 ∈ direct := inGroup2 (by decide)
theorem named_SCTLR2_EL1 : .bBitVec_64 .SCTLR2_EL1 ∈ direct := inGroup2 (by decide)
theorem named_SCTLR2_EL2 : .bBitVec_64 .SCTLR2_EL2 ∈ direct := inGroup2 (by decide)
theorem named_SCTLR2_EL3 : .bBitVec_64 .SCTLR2_EL3 ∈ direct := inGroup2 (by decide)
theorem named_SCTLR_EL1 : .bBitVec_64 .SCTLR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_SCTLR_EL2 : .bBitVec_64 .SCTLR_EL2 ∈ direct := inGroup2 (by decide)
theorem named_SCTLR_EL3 : .bBitVec_64 .SCTLR_EL3 ∈ direct := inGroup2 (by decide)
theorem named_SCTLR_S : .bBitVec_32 .SCTLR_S ∈ direct := inGroup2 (by decide)
theorem named_SMCR_EL1 : .bBitVec_64 .SMCR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_SMCR_EL2 : .bBitVec_64 .SMCR_EL2 ∈ direct := inGroup2 (by decide)
theorem named_SMCR_EL3 : .bBitVec_64 .SMCR_EL3 ∈ direct := inGroup2 (by decide)
theorem named_SPIDEN : .bSignal .SPIDEN ∈ direct := inGroup2 (by decide)
theorem named_SPSR_EL1 : .bBitVec_64 .SPSR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_SPSR_EL2 : .bBitVec_64 .SPSR_EL2 ∈ direct := inGroup2 (by decide)
theorem named_TCR2_EL1 : .bBitVec_64 .TCR2_EL1 ∈ direct := inGroup2 (by decide)
theorem named_TCR2_EL2 : .bBitVec_64 .TCR2_EL2 ∈ direct := inGroup2 (by decide)
theorem named_TCR_EL1 : .bBitVec_64 .TCR_EL1 ∈ direct := inGroup2 (by decide)
theorem named_TCR_EL2 : .bBitVec_64 .TCR_EL2 ∈ direct := inGroup2 (by decide)
theorem named_TCR_EL3 : .bBitVec_64 .TCR_EL3 ∈ direct := inGroup2 (by decide)
theorem named_TTBCR_S : .bBitVec_32 .TTBCR_S ∈ direct := inGroup2 (by decide)
theorem named_TTBR0_EL3 : .bBitVec_64 .TTBR0_EL3 ∈ direct := inGroup2 (by decide)

private theorem inGroup3 {l : Loc} (h : l ∈ group3) : l ∈ direct := List.mem_append_left _
    (List.mem_append_right _ h)
theorem named_TTBR0_NS : .bBitVec_64 .TTBR0_NS ∈ direct := inGroup3 (by decide)
theorem named_TTBR0_S : .bBitVec_64 .TTBR0_S ∈ direct := inGroup3 (by decide)
theorem named_TTBR1_EL2 : .bBitVec_128 .TTBR1_EL2 ∈ direct := inGroup3 (by decide)
theorem named_TTBR1_NS : .bBitVec_64 .TTBR1_NS ∈ direct := inGroup3 (by decide)
theorem named_TTBR1_S : .bBitVec_64 .TTBR1_S ∈ direct := inGroup3 (by decide)
theorem named_VBAR_EL1 : .bBitVec_64 .VBAR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_VBAR_EL2 : .bBitVec_64 .VBAR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_VBAR_S : .bBitVec_32 .VBAR_S ∈ direct := inGroup3 (by decide)
theorem named_VDISR_EL2 : .bBitVec_64 .VDISR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_VSESR_EL2 : .bBitVec_64 .VSESR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_ZCR_EL1 : .bBitVec_64 .ZCR_EL1 ∈ direct := inGroup3 (by decide)
theorem named_ZCR_EL2 : .bBitVec_64 .ZCR_EL2 ∈ direct := inGroup3 (by decide)
theorem named_ZCR_EL3 : .bBitVec_64 .ZCR_EL3 ∈ direct := inGroup3 (by decide)
theorem named__CPACR : .bBitVec_32 ._CPACR ∈ direct := inGroup3 (by decide)
theorem named__DBGOSDLR : .bBitVec_32 ._DBGOSDLR ∈ direct := inGroup3 (by decide)
theorem named__DBGPRCR : .bBitVec_32 ._DBGPRCR ∈ direct := inGroup3 (by decide)
theorem named__DormantCtlReg : .bBitVec_32 ._DormantCtlReg ∈ direct := inGroup3 (by decide)
theorem named__EDECCR : .bBitVec_32 ._EDECCR ∈ direct := inGroup3 (by decide)
theorem named__EDSCR : .bBitVec_32 ._EDSCR ∈ direct := inGroup3 (by decide)
theorem named__HCPTR : .bBitVec_32 ._HCPTR ∈ direct := inGroup3 (by decide)
theorem named__HCR : .bBitVec_32 ._HCR ∈ direct := inGroup3 (by decide)
theorem named__HPFAR : .bBitVec_32 ._HPFAR ∈ direct := inGroup3 (by decide)
theorem named__HSCTLR : .bBitVec_32 ._HSCTLR ∈ direct := inGroup3 (by decide)
theorem named__HVBAR : .bBitVec_32 ._HVBAR ∈ direct := inGroup3 (by decide)

private theorem inGroup4 {l : Loc} (h : l ∈ group4) : l ∈ direct := List.mem_append_right _ h
theorem named__PC : .field ._PC ∈ direct := inGroup4 (by decide)
theorem named__SCTLR_NS : .bBitVec_32 ._SCTLR_NS ∈ direct := inGroup4 (by decide)
theorem named__SPSR_hyp : .bBitVec_32 ._SPSR_hyp ∈ direct := inGroup4 (by decide)
theorem named__SPSR_svc : .bBitVec_32 ._SPSR_svc ∈ direct := inGroup4 (by decide)
theorem named__TTBCR_NS : .bBitVec_32 ._TTBCR_NS ∈ direct := inGroup4 (by decide)
theorem named__TTBR0_EL1 : .bBitVec_128 ._TTBR0_EL1 ∈ direct := inGroup4 (by decide)
theorem named__TTBR0_EL2 : .bBitVec_128 ._TTBR0_EL2 ∈ direct := inGroup4 (by decide)
theorem named__TTBR1_EL1 : .bBitVec_128 ._TTBR1_EL1 ∈ direct := inGroup4 (by decide)
theorem named__VBAR_NS : .bBitVec_32 ._VBAR_NS ∈ direct := inGroup4 (by decide)
theorem named__VDFSR : .bBitVec_32 ._VDFSR ∈ direct := inGroup4 (by decide)
theorem named__ZA : .field ._ZA ∈ direct := inGroup4 (by decide)
theorem named___GIC_Pending : .bOption_InterruptID .__GIC_Pending ∈ direct := inGroup4 (by decide)
theorem named___ThisInstr : .bBitVec_32 .__ThisInstr ∈ direct := inGroup4 (by decide)
theorem named___max_implemented_smeveclen : .bInt .__max_implemented_smeveclen ∈ direct :=
  inGroup4 (by decide)
theorem named___max_implemented_sveveclen : .bInt .__max_implemented_sveveclen ∈ direct :=
  inGroup4 (by decide)
theorem named___num_ctx_breakpoints : .bInt .__num_ctx_breakpoints ∈ direct := inGroup4 (by decide)

elab "system_aux_member" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some loc := target.getAppArgs.find? (fun x =>
      x.getAppNumArgs == 1 && x.getAppFn.constName?.any (fun n => (`IsaWitness.Std.Loc).isPrefixOf
                                                         n)) |
    throwError "No literal typed location"
  let some key := loc.getAppArgs.back?.bind Expr.constName? | throwError "No literal register key"
  let lemma := Name.str `IsaWitness.Std.UserView.ConcreteSystemAuxScope ("named_" ++ key.getString!)
  unless (← getEnv).contains lemma do throwError "Register key is outside this direct scope: {key}"
  let proof ← mkAppM ``ConcreteSystemAgreement.directIn #[mkConst lemma]
  goal.assign proof

end
end IsaWitness.Std.UserView.ConcreteSystemAuxScope
