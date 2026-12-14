/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.BrbReadLow

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.Decode

namespace IsaWitness.ModelIface.Step.SysReg.Brb
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem read_undefined [IsaWitness.ModelIface.Step.StepFacts]
    (op0 op1 crn crm op2 t : Int) (hp :
      op0 = 2 ∧ op1 = 1 ∧ crn = 8 ∧ 0 ≤ crm ∧ crm ≤ 15 ∧
      (op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 4 ∨ op2 = 5 ∨ op2 = 6)) :
    Undefined (AArch64_AutoGen_SysRegRead EL0
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  by_cases lo : crm < 8
  · exact read_undefined_low op0 op1 crn crm op2 t hp lo
  rcases hp with ⟨rfl, rfl, rfl, h1, h2, hop2⟩
  have hcrm : crm = 8 ∨ crm = 9 ∨ crm = 10 ∨ crm = 11 ∨
      crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm = 15 := by omega
  rcases hcrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hop2 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_2c600906402c2b67_el0 _ _ _ _ _ _ _ s hs)
  · exact hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_e1966593749d3d3f_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 8 3
    0) t s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_b9c401f4aafa6cae_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_6c58e23173be8c63_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_b1d7d5499745f113_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_39b283daffc26b48_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_5d1dd861f0ff77ac_el0 _ _ _ _ _ _ _ s hs)
  · exact hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_867cb054c07cff2f_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 9 3
    0) t s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_f2e343a383a585f8_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_956d322b1e39b0ab_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_832b319ba0979511_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a1836a366d3770a4_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_0dff5d276a18ac1b_el0 _ _ _ _ _ _ _ s hs)
  · exact hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_6c5c1f71c6436b80_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 10
    3 0) t s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_71b2c8fc1498b4b2_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_004189f53be4d3aa_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_561515c0c6afe1b8_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_af7e58d50faba266_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_d0c46fd015ceb879_el0 _ _ _ _ _ _ _ s hs)
  · exact hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_97cc6af3e6810121_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 11
    3 0) t s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_1af5178ad600d3a5_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_12a374a1337f2158_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_66c1c459776c066e_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_4a26f7681cbb4b61_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_5328c51266b81007_el0 _ _ _ _ _ _ _ s hs)
  · exact hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_843d617412783cba_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 12
    3 0) t s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_6d006e7c7c1ea2f2_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_ea333ab47e4a6f1e_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_ef5027149f4fd69e_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_f716b6b4ae3bca3e_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_a11664a8ed6f4106_el0 _ _ _ _ _ _ _ s hs)
  · exact hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_52d32e2fdd778cdd_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 13
    3 0) t s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_836220a18820905f_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_4ae3373d3e11ea10_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_d2ff5f8a61d06f9b_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_ae456def5b2d3877_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_1238ef792e876294_el0 _ _ _ _ _ _ _ s hs)
  · exact hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_cf9b7af02d181adc_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 14
    3 0) t s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a19b60211eaf5d17_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_68f733837a85950e_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_629d83cb2c3319a3_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_1f756e7f398b2913_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_cd25feee447def98_el0 _ _ _ _ _ _ _ s hs)
  · exact hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_5b4b28442256ea43_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 15
    3 0) t s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_901e3d710db08495_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_f576b69cab3c9e91_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_33c4b2eee9151575_el0 _ _ _ _ _ _ _ s hs)
  · exact hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_e84fec146c0ec53c_el0 _ _ _ _ _ _ _ s hs)

end IsaWitness.ModelIface.Step.SysReg.Brb
