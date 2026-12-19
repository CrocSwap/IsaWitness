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

theorem autoGenRead_noOk_of_pmevB1 {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (hTrap : SysTrapExc W sX E)
    (crm op2 t : Int) (hcrm1 : 14 ≤ crm) (hcrm2 : crm ≤ 15) (hop21 : 0 ≤ op2) (hop22 : op2 ≤ 7) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead EL0
      (integer_subrange 3 1 0) (integer_subrange 3 2 0)
      (integer_subrange 14 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  have hcrm : crm = 14 ∨ crm = 15 := by omega
  have hop2 : op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 3 ∨
      op2 = 4 ∨ op2 = 5 ∨ op2 = 6 ∨ op2 = 7 := by omega
  rcases hcrm with rfl | rfl <;>
    rcases hop2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_6096f129eb2ac985)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_161a91be0c63b6f4)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_c8e92c1375bb4b38)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_187174725e559008)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_b06bc5007c474af3)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_13c3c0867de835a2)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_74117943f83c7293)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_c8e002b2195e5a12)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_cd99afc01b24bf2b)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_953a504769c668b0)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_3420cbf7b2d038f8)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_6f9a48444f4b276b)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_82c0bc230c1e3204)
  · exact agr_hit2 rfl rfl rfl (by proj_pmev_read_noOk ctx hTrap
    PMCCFILTR_EL0_SysRegRead_5ac92cf4fcc5c832)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
