/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.WrapReadKit
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead09
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead10
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead11
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead12

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg.Projected
open IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite

namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [h03A : IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [h03B : IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

theorem agr_hit9 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegRead__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegRead__seg4 el op0 op1 crn op2 crm t = pure true)
    (h5 : AArch64_AutoGen_SysRegRead__seg5 el op0 op1 crn op2 crm t = pure true)
    (h6 : AArch64_AutoGen_SysRegRead__seg6 el op0 op1 crn op2 crm t = pure true)
    (h7 : AArch64_AutoGen_SysRegRead__seg7 el op0 op1 crn op2 crm t = pure true)
    (h8 : AArch64_AutoGen_SysRegRead__seg8 el op0 op1 crn op2 crm t = pure true)
    (h9 : AArch64_AutoGen_SysRegRead__seg9 el op0 op1 crn op2 crm t = h)
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  exact hr

def ReadBrbNoOk (op0 op1 crn crm op2 : Int) : Prop :=
  op0 = 2 ∧ op1 = 1 ∧ crn = 8 ∧ 0 ≤ crm ∧ crm ≤ 15 ∧
  (op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 4 ∨ op2 = 5 ∨ op2 = 6)

theorem autoGenRead_noOk_of_brb {W : Footprint} {sX : State} {E : State → Prop}
    (op0 op1 crn crm op2 t : Int) (hp : ReadBrbNoOk op0 op1 crn crm op2) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead EL0
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  rcases hp with ⟨rfl, rfl, rfl, h1, h2, hop2⟩
  have hcrm : crm = 0 ∨ crm = 1 ∨ crm = 2 ∨ crm = 3 ∨ crm = 4 ∨ crm = 5 ∨ crm = 6 ∨ crm = 7 ∨
      crm = 8 ∨ crm = 9 ∨ crm = 10 ∨ crm = 11 ∨ crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm = 15 := by
        omega
  rcases hcrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hop2 with rfl | rfl | rfl | rfl | rfl | rfl

  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_ecdadc5359d94302_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_995cc54bcb3d899c_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 0 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_61af63a696814dc5_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_059543eab5e966b1_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_442e3527ac440384_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 5 2 0) (integer_subrange 0 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_d83abc0d01ceb716_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_06cfcedba145d8be_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_612f81995305025e_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 1 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_2def60c5cd956968_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_ca6fd21020d85edf_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_6a646a8b097b9662_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 5 2 0) (integer_subrange 1 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_3acb3c110dfc9028_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_e899a449a42d0451_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_5dedf70f29c9772d_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 2 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_cea01bf612be4740_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_167b0f9ad00f744c_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_42de11a512022e40_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 5 2 0) (integer_subrange 2 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_f85da45410915871_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_f4230c6e2734deb4_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_54e43d4416534fcb_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 3 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_c2018b407cd053ad_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_76723f8ffeba3316_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_3ce62e599c7c836c_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 5 2 0) (integer_subrange 3 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_523b8e4201ff85d3_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_48bbd285cc41ccf1_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_a985e159abb6644f_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 4 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_45c85163047bb4e9_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_b4a0ffb7768f7021_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_1c94f14d1fd6245f_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 5 2 0) (integer_subrange 4 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_78b71d697e3a7c27_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_923e32fe7fade07e_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_4a79da6f3039aa0b_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 5 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a58bd53c7eda75fe_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_d553e16381f68050_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_0b650e0ab6d1b44c_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 5 2 0) (integer_subrange 5 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_d0b2b38c41380e27_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_0b0a91ffc847ffa1_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_7c36b32dfd995b27_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 6 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_0b4f89fe1c4542ef_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_f0d2234cd65ac731_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_1ffd06111e3a6e95_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 5 2 0) (integer_subrange 6 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_e6294ef271ec9fdd_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_d6c042d579aad6ae_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_0343a6528d6efd4c_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 7 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_2323d292faaf2c52_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_97b6117930948ca0_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_2ff088f1ef08febc_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_0763623dddebed93_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_2c600906402c2b67_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_e1966593749d3d3f_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 8 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_b9c401f4aafa6cae_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_6c58e23173be8c63_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_b1d7d5499745f113_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_39b283daffc26b48_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_5d1dd861f0ff77ac_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_867cb054c07cff2f_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 9 3
    0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_f2e343a383a585f8_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_956d322b1e39b0ab_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_832b319ba0979511_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a1836a366d3770a4_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_0dff5d276a18ac1b_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_6c5c1f71c6436b80_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 10
    3 0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_71b2c8fc1498b4b2_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_004189f53be4d3aa_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_561515c0c6afe1b8_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_af7e58d50faba266_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_d0c46fd015ceb879_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_97cc6af3e6810121_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 11
    3 0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_1af5178ad600d3a5_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_12a374a1337f2158_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_66c1c459776c066e_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_4a26f7681cbb4b61_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_5328c51266b81007_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_843d617412783cba_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 12
    3 0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_6d006e7c7c1ea2f2_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_ea333ab47e4a6f1e_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_ef5027149f4fd69e_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_f716b6b4ae3bca3e_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_a11664a8ed6f4106_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_52d32e2fdd778cdd_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 13
    3 0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_836220a18820905f_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_4ae3373d3e11ea10_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_d2ff5f8a61d06f9b_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_ae456def5b2d3877_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_1238ef792e876294_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_cf9b7af02d181adc_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 14
    3 0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a19b60211eaf5d17_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_68f733837a85950e_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_629d83cb2c3319a3_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_1f756e7f398b2913_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_cd25feee447def98_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_5b4b28442256ea43_el0 EL0 (integer_subrange 2 1 0)
    (integer_subrange 1 2 0) (integer_subrange 8 3 0) (integer_subrange 1 2 0) (integer_subrange 15
    3 0) t s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_901e3d710db08495_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBINF_EL1_SysRegRead_f576b69cab3c9e91_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBSRC_EL1_SysRegRead_33c4b2eee9151575_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
    SystemEl0Undefined.BRBTGT_EL1_SysRegRead_e84fec146c0ec53c_el0 _ _ _ _ _ _ _ s hs)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
