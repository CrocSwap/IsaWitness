/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.WrapReadPmuBase

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg
open IsaWitness.ModelIface.Step.SysReg.WrapWrite

namespace IsaWitness.ModelIface.Step.SysReg.WrapRead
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
  have hcrm : crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm = 15 := by omega
  have hop2 : op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 3 ∨
      op2 = 4 ∨ op2 = 5 ∨ op2 = 6 ∨ op2 = 7 := by omega
  rcases hcrm with rfl | rfl | rfl | rfl <;>
    rcases hop2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_303aca4655281092)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_49df7d27e017454d)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_1dbe5107f25be020)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_264c590d45142978)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_12c2ea6445066d74)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_59df350d04568b64)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_1a04be91449acb40)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_a6915f5d07275c6c)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_1f37321b901f8989)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_50be283a37e4fd31)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_4d7b8571d7d827fa)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_073a4fe6d2f5a921)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_14beb5e8e42eceb3)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_d41d3960b7ebf0de)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_6096f129eb2ac985)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_161a91be0c63b6f4)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_c8e92c1375bb4b38)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_187174725e559008)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_b06bc5007c474af3)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_13c3c0867de835a2)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_74117943f83c7293)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_c8e002b2195e5a12)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_cd99afc01b24bf2b)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_953a504769c668b0)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_3420cbf7b2d038f8)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_6f9a48444f4b276b)
  · exact agr_hit4 rfl rfl rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMEVTYPER_EL0_SysRegRead_82c0bc230c1e3204)
  · exact agr_hit2 rfl rfl rfl (by pmev_read_noOk ctx hTrap
    PMCCFILTR_EL0_SysRegRead_5ac92cf4fcc5c832)

end IsaWitness.ModelIface.Step.SysReg.WrapRead
