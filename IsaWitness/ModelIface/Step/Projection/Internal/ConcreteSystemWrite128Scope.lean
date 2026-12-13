/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemWrite128Scope
open IsaWitness.Std IsaWitness.Std.UserView
open Lean Elab Tactic Meta
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
public section

def group0 : List Loc :=
  [.bBitVec_64 .HCRX_EL2,
   .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .HFGWTR2_EL2,
   .bBitVec_64 .HFGWTR_EL2,
   .bBitVec_64 .HTTBR,
   .bBitVec_64 .PAR_NS,
   .bBitVec_64 .PAR_S,
   .bBitVec_128 .RCWMASK_EL1,
   .bBitVec_128 .RCWSMASK_EL1,
   .bBitVec_64 .SCR_EL3,
   .bBitVec_64 .SCTLR2_EL1,
   .bBitVec_64 .SCTLR2_EL2,
   .bBitVec_64 .SCTLR_EL1,
   .bBitVec_64 .SCTLR_EL2,
   .field .TSTATE,
   .bBitVec_128 .TTBR1_EL2,
   .bBitVec_64 .VNCR_EL2,
   .bBitVec_64 .VTTBR,
   .bBitVec_128 ._PAR_EL1]

@[expose] def direct : List Loc :=
  group0

private theorem inGroup0 {l : Loc} (h : l ∈ group0) : l ∈ direct := h
theorem named_HCRX_EL2 : .bBitVec_64 .HCRX_EL2 ∈ direct := inGroup0 (by decide)
theorem named_HCR_EL2 : .bBitVec_64 .HCR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_HFGWTR2_EL2 : .bBitVec_64 .HFGWTR2_EL2 ∈ direct := inGroup0 (by decide)
theorem named_HFGWTR_EL2 : .bBitVec_64 .HFGWTR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_HTTBR : .bBitVec_64 .HTTBR ∈ direct := inGroup0 (by decide)
theorem named_PAR_NS : .bBitVec_64 .PAR_NS ∈ direct := inGroup0 (by decide)
theorem named_PAR_S : .bBitVec_64 .PAR_S ∈ direct := inGroup0 (by decide)
theorem named_RCWMASK_EL1 : .bBitVec_128 .RCWMASK_EL1 ∈ direct := inGroup0 (by decide)
theorem named_RCWSMASK_EL1 : .bBitVec_128 .RCWSMASK_EL1 ∈ direct := inGroup0 (by decide)
theorem named_SCR_EL3 : .bBitVec_64 .SCR_EL3 ∈ direct := inGroup0 (by decide)
theorem named_SCTLR2_EL1 : .bBitVec_64 .SCTLR2_EL1 ∈ direct := inGroup0 (by decide)
theorem named_SCTLR2_EL2 : .bBitVec_64 .SCTLR2_EL2 ∈ direct := inGroup0 (by decide)
theorem named_SCTLR_EL1 : .bBitVec_64 .SCTLR_EL1 ∈ direct := inGroup0 (by decide)
theorem named_SCTLR_EL2 : .bBitVec_64 .SCTLR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_TSTATE : .field .TSTATE ∈ direct := inGroup0 (by decide)
theorem named_TTBR1_EL2 : .bBitVec_128 .TTBR1_EL2 ∈ direct := inGroup0 (by decide)
theorem named_VNCR_EL2 : .bBitVec_64 .VNCR_EL2 ∈ direct := inGroup0 (by decide)
theorem named_VTTBR : .bBitVec_64 .VTTBR ∈ direct := inGroup0 (by decide)
theorem named__PAR_EL1 : .bBitVec_128 ._PAR_EL1 ∈ direct := inGroup0 (by decide)

elab "system_write128_member" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some loc := target.getAppArgs.find? (fun x =>
      x.getAppNumArgs == 1 && x.getAppFn.constName?.any (fun n => (`IsaWitness.Std.Loc).isPrefixOf
                                                         n)) |
    throwError "No literal typed location"
  let some key := loc.getAppArgs.back?.bind Expr.constName? | throwError "No literal register key"
  let lemma := Name.str `IsaWitness.Std.UserView.ConcreteSystemWrite128Scope
      ("named_" ++ key.getString!)
  unless (← getEnv).contains lemma do throwError "Register key is outside this direct scope: {key}"
  let proof ← mkAppM ``ConcreteSystemAgreement.directIn #[mkConst lemma]
  goal.assign proof

end
end IsaWitness.Std.UserView.ConcreteSystemWrite128Scope
