/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

theorem autoGenRead_noOk_of_pmevA0 {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (hTrap : SysTrapExc W sX E)
    (crm op2 t : Int) (hcrm1 : 8 ≤ crm) (hcrm2 : crm ≤ 9) (hop21 : 0 ≤ op2) (hop22 : op2 ≤ 7) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead EL0
      (integer_subrange 3 1 0) (integer_subrange 3 2 0)
      (integer_subrange 14 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  have hcrm : crm = 8 ∨ crm = 9 := by omega
  have hop2 : op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 3 ∨
      op2 = 4 ∨ op2 = 5 ∨ op2 = 6 ∨ op2 = 7 := by omega
  rcases hcrm with rfl | rfl <;>
    rcases hop2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_3152dcccddae7402)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_10f19f05478e0298)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_0593376102dfa06d)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_1182d540f254acac)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
