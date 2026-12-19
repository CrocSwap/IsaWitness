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

theorem autoGenRead_noOk_of_pmevA1 {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (hTrap : SysTrapExc W sX E)
    (crm op2 t : Int) (hcrm1 : 10 ≤ crm) (hcrm2 : crm ≤ 11) (hop21 : 0 ≤ op2) (hop22 : op2 ≤ 7) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead EL0
      (integer_subrange 3 1 0) (integer_subrange 3 2 0)
      (integer_subrange 14 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  have hcrm : crm = 10 ∨ crm = 11 := by omega
  have hop2 : op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 3 ∨
      op2 = 4 ∨ op2 = 5 ∨ op2 = 6 ∨ op2 = 7 := by omega
  rcases hcrm with rfl | rfl <;>
    rcases hop2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_53822901bce95688)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84)
  · exact agr_unalloc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by
    cases h) (fun h => by cases h)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
