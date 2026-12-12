/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead09
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead10
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead11
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead12
import all IsaWitness.Std.Cycle.Proof.S3SysUnalloc
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.UnallocatedSystemWrite
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import Lean

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open SysOpsW IsaWitness.Std.SimdAccess Decode
attribute [local irreducible] IsaWitness.Std.SimdAccess.el2Sites
variable {W : Footprint} {sX : State}

private theorem undef {H : SailM Unit} (h : ∀ s : State, s.regs.PSTATE.EL = 0#2 →
    H s = .error (.User (.Error_Undefined ())) s) : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) H := by
  intro s hs
  rw [h s (((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0)]
  exact ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using hs.1.1⟩

private theorem step8 {c : Prop} [Decidable c] {H : SailM Unit} {B : SailM Bool} {k : Bool → SailM Unit}
    (hh : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) H) (hb : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) (B >>= k)) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) ((if c then (H >>= fun _ => pure false) else B) >>= k) := by
  split
  · exact g_bind (Is := fun _ => False) (g_bind (Is := fun _ => False) hh (fun _ _ h => h.elim)) (fun _ _ h => h.elim)
  · exact hb

public theorem brb8_stop (el : BitVec 2) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (k : Bool → SailM Unit) (hk : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) (k true)) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) (AArch64_AutoGen_SysRegRead__seg8 el 2#2 1#3 8#4 op2 crm t >>= k) := by
  simp only [AArch64_AutoGen_SysRegRead__seg8, BitVec.reduceBEq, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_f576b69cab3c9e91_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_68f733837a85950e_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_4ae3373d3e11ea10_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_ea333ab47e4a6f1e_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_12a374a1337f2158_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_004189f53be4d3aa_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_956d322b1e39b0ab_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_6c58e23173be8c63_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_97b6117930948ca0_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_f0d2234cd65ac731_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_d553e16381f68050_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_b4a0ffb7768f7021_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_76723f8ffeba3316_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_167b0f9ad00f744c_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_ca6fd21020d85edf_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_059543eab5e966b1_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_cd25feee447def98_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_1238ef792e876294_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_a11664a8ed6f4106_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_5328c51266b81007_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_d0c46fd015ceb879_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_0dff5d276a18ac1b_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_5d1dd861f0ff77ac_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_2c600906402c2b67_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_d6c042d579aad6ae_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_0b0a91ffc847ffa1_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_923e32fe7fade07e_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_48bbd285cc41ccf1_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_f4230c6e2734deb4_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_e899a449a42d0451_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_06cfcedba145d8be_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_ecdadc5359d94302_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_e84fec146c0ec53c_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_1f756e7f398b2913_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_ae456def5b2d3877_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_f716b6b4ae3bca3e_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_4a26f7681cbb4b61_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_af7e58d50faba266_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a1836a366d3770a4_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_39b283daffc26b48_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_0763623dddebed93_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_e6294ef271ec9fdd_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_d0b2b38c41380e27_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_78b71d697e3a7c27_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_523b8e4201ff85d3_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_f85da45410915871_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_3acb3c110dfc9028_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_d83abc0d01ceb716_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_901e3d710db08495_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a19b60211eaf5d17_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_836220a18820905f_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_6d006e7c7c1ea2f2_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_1af5178ad600d3a5_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_71b2c8fc1498b4b2_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_f2e343a383a585f8_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_b9c401f4aafa6cae_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_2323d292faaf2c52_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_0b4f89fe1c4542ef_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a58bd53c7eda75fe_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_45c85163047bb4e9_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_c2018b407cd053ad_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_cea01bf612be4740_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_2def60c5cd956968_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_61af63a696814dc5_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_33c4b2eee9151575_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_629d83cb2c3319a3_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_d2ff5f8a61d06f9b_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_ef5027149f4fd69e_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_66c1c459776c066e_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_561515c0c6afe1b8_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_832b319ba0979511_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_b1d7d5499745f113_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine step8 (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_2ff088f1ef08febc_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  exact g_pure_bind true hk

end IsaWitness.Std.Cycle.Proof.SysGen
