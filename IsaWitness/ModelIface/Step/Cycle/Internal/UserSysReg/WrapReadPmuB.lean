/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WrapReadPmuB0
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WrapReadPmuB1
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WrapReadPmuBase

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
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem autoGenRead_noOk_of_pmevB {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (hTrap : SysTrapExc W sX E)
    (crm op2 t : Int) (hcrm1 : 12 ≤ crm) (hcrm2 : crm ≤ 15) (hop21 : 0 ≤ op2) (hop22 : op2 ≤ 7) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead EL0
      (integer_subrange 3 1 0) (integer_subrange 3 2 0)
      (integer_subrange 14 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  by_cases h : crm ≤ 13
  · exact autoGenRead_noOk_of_pmevB0 ctx hTrap crm op2 t hcrm1 h hop21 hop22
  · exact autoGenRead_noOk_of_pmevB1 ctx hTrap crm op2 t (by omega) hcrm2 hop21 hop22

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
