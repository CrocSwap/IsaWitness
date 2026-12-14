/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.WrapReadPmuA
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.WrapReadPmuB

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg.Projected
open IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite

namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

def ReadPmuNoOk (op0 op1 crn crm op2 : Int) : Prop :=
  (op0 = 3 ∧ op1 = 3 ∧ crn = 14 ∧ 8 ≤ crm ∧ crm ≤ 15 ∧ 0 ≤ op2 ∧ op2 ≤ 7) ∨
  (op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 1)

theorem autoGenRead_noOk_of_pmu {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (hTrap : SysTrapExc W sX E)
    (op0 op1 crn crm op2 t : Int) (hp : ReadPmuNoOk op0 op1 crn crm op2) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead EL0
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  rcases hp with ⟨rfl, rfl, rfl, hcrm1, hcrm2, hop21, hop22⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hle : crm ≤ 11
    · exact autoGenRead_noOk_of_pmevA ctx hTrap crm op2 t hcrm1 hle hop21 hop22
    · exact autoGenRead_noOk_of_pmevB ctx hTrap crm op2 t (by omega) hcrm2 hop21 hop22
  · exact agr_hit4 rfl rfl rfl rfl rfl (pmxevtyper_el0_read_noOk ctx hTrap _ _ _ _ _ _ _)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
