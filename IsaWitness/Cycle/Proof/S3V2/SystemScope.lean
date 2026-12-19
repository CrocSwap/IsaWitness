/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Interface.S3.CensusDefs

@[expose] public noncomputable section
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- The call-argument scope of the terminal `MRS` / `MSR` calls matching `SysRegDispatchOKV2`. -/
def SysRWScopeV2 : SysOp → Prop
  | .read op0 op1 crn crm op2 _ => EncRange op0 op1 crn crm op2 ∧ SysGen.NotImpDefEnc op0 crn
  | .write op0 op1 crn crm op2 _ => EncRange op0 op1 crn crm op2 ∧ SysGen.NotImpDefEnc op0 crn ∧
                                      NotPmuTempxtEnc op0 op1 crn crm op2 ∧
      NotDbgTempxtEnc op0 op1 crn crm op2 ∧ NotGicTempxtEnc op0 op1 crn crm op2
  | _ => True

/-- The terminal `MRS` / `MSR` calls outside the IMPLEMENTATION DEFINED space. -/
abbrev SysRWImpScope : SysOp → Prop := SysRWScopeV2

/-- The extra conjunct of the widened scope, per call: `MRS` / `MSR` outside the IMPDEF space, and
the configuration at
every system-register call. -/
def ExtraImpQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, u, .sys op => SysRWImpScope op ∧ CfgScope u
  | _, _, _ => True

/-- The land run scope, widened (proposal (a)): `LandScopeQ` and `MRS` / `MSR` outside the IMPDEF
  space. -/
def LandScopeQImp {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop := LandScopeQ
    u c ∧ ExtraImpQ u c

end IsaWitness.Std.Cycle.Proof
