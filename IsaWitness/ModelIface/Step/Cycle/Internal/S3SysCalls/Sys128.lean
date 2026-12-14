/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.Sys128T1a
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.Sys128T1b
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.Sys128T1c

@[expose] public noncomputable section

/-! # 128-bit system dispatch at EL0 (MRRS / MSRR / SYSP) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {W : Footprint} {sX : State} {Iw E : State → Prop}

theorem autoGen_sysRegRead128 (hIw : ∀ v, ExecInvW W sX v → Iw v)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t t2 : Int)
    (himp : ((op0 == 0b01#2 || op0 == 0b11#2) &&
      (crn == 0b1011#4 || crn == 0b1111#4)) = false)
    (hU : Ps W sX Iw E (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm true t)) :
    Ps W sX Iw E (AArch64_AutoGen_SysRegRead128 el op0 op1 crn op2 crm t t2) := by
  unfold AArch64_AutoGen_SysRegRead128
  refine ps_ite _ (ps_undef hIw
    (Op128.PAR_EL1_SysRegRead128_8206ac7c9b0eef57 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.RCWSMASK_EL1_SysRegRead128_7cac5e35b1fae5f9 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR1_EL2_SysRegRead128_ae708511fcb38e92 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR1_EL1_SysRegRead128_16388106e031d578 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR0_EL2_SysRegRead128_05dc18b820cc86b7 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR0_EL1_SysRegRead128_e74a87d5451e7769 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.VTTBR_EL2_SysRegRead128_a9b3226c12a0e07e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR0_EL1_SysRegRead128_ef7a13f49fb9674d el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite_not (fun hc => ?_) ?_
  · obtain ⟨hc, -⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hc, -⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨-, hx⟩ := Bool.and_eq_true_iff.mp hc
    have h2 := crnBits_imp crn hx
    rw [beq_iff_eq] at hk; subst hk; simp [h2] at himp
  refine ps_ite _ (ps_undef hIw
    (Op128.RCWMASK_EL1_SysRegRead128_7c7466f3a5148cfe el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR1_EL2_SysRegRead128_712360e50061655a el op0 op1 crn op2 crm t t2)) ?_
  exact hU

theorem autoGen_sysRegWrite128 (hIw : ∀ v, ExecInvW W sX v → Iw v)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t t2 : Int)
    (himp : ((op0 == 0b01#2 || op0 == 0b11#2) &&
      (crn == 0b1011#4 || crn == 0b1111#4)) = false)
    (hU : Ps W sX Iw E (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm false t)) :
    Ps W sX Iw E (AArch64_AutoGen_SysRegWrite128 el op0 op1 crn op2 crm t t2) := by
  unfold AArch64_AutoGen_SysRegWrite128
  refine ps_ite _ (ps_undef hIw
    (Op128.PAR_EL1_SysRegWrite128_e67f3244d494abe6 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.RCWSMASK_EL1_SysRegWrite128_d70b97b0479af313 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR1_EL2_SysRegWrite128_4bfd1913f2c26b7d el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR1_EL1_SysRegWrite128_d20c29029eb4ed94 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR0_EL2_SysRegWrite128_db720477dd35bd78 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR0_EL1_SysRegWrite128_66ee61de597f133e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.VTTBR_EL2_SysRegWrite128_3ec09d9d33270957 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR0_EL1_SysRegWrite128_8ea27f288a4b152e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite_not (fun hc => ?_) ?_
  · obtain ⟨hc, -⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hc, -⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨-, hx⟩ := Bool.and_eq_true_iff.mp hc
    have h2 := crnBits_imp crn hx
    rw [beq_iff_eq] at hk; subst hk; simp [h2] at himp
  refine ps_ite _ (ps_undef hIw
    (Op128.RCWMASK_EL1_SysRegWrite128_b8a59eaf95f35a5f el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TTBR1_EL2_SysRegWrite128_c87556637100112b el op0 op1 crn op2 crm t t2)) ?_
  exact hU

theorem autoGen_sysOpsWrite128 (hIw : ∀ v, ExecInvW W sX v → Iw v)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t t2 : Int)
    (himp : ((op0 == 0b01#2 || op0 == 0b11#2) &&
      (crn == 0b1011#4 || crn == 0b1111#4)) = false)
    (hU : Ps W sX Iw E (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm false t)) :
    Ps W sX Iw E (AArch64_AutoGen_SysOpsWrite128 el op0 op1 crn op2 crm t t2) := by
  unfold AArch64_AutoGen_SysOpsWrite128
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE3IS_SysOpsWrite128_46b2dc8d96c6ca59 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE3IS_SysOpsWrite128_b118fa02f013962a el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAALE1OS_SysOpsWrite128_323a394d866290cd el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAALE1OS_SysOpsWrite128_4c241ac6279d85ce el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE3IS_SysOpsWrite128_436ad5bd6c95d188 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE3IS_SysOpsWrite128_41a3b7f5eb2783af el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE2OS_SysOpsWrite128_9f4cafd772ff7049 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE2OS_SysOpsWrite128_a8e74684c20ce76a el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2LE1_SysOpsWrite128_a67ad741d30f9316 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2LE1_SysOpsWrite128_0213d7545787eba6 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE1IS_SysOpsWrite128_642964df3a972e1f el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE1IS_SysOpsWrite128_3c8e3a9292561f7f el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE3IS_SysOpsWrite128_c86e34b8232f3903 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE3IS_SysOpsWrite128_df84b0484150f9e9 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE1IS_SysOpsWrite128_07c7343c7a06f43b el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE1IS_SysOpsWrite128_7b5e59f759169cbe el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE1OS_SysOpsWrite128_3cce7186e158fbef el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE1OS_SysOpsWrite128_3dad834e560485db el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2LE1IS_SysOpsWrite128_86e34ca39816527e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2LE1IS_SysOpsWrite128_e4198c9938d9ac42 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE3OS_SysOpsWrite128_e22bb7777364db32 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE3OS_SysOpsWrite128_f558b9d9636e92e8 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE1OS_SysOpsWrite128_953ff681e796131f el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE1OS_SysOpsWrite128_52f9177ad8036aaf el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE2OS_SysOpsWrite128_4cbf07be986045b1 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE2OS_SysOpsWrite128_cdc44a4c2d2759bb el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE3IS_SysOpsWrite128_2e388db98e6348e6 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE3IS_SysOpsWrite128_46d9aa7cf0e1fea9 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE2OS_SysOpsWrite128_056a89fd4c4c08d4 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE2OS_SysOpsWrite128_e6b87760c99e44b3 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2E1_SysOpsWrite128_97574c637b9ec852 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2E1_SysOpsWrite128_769364ab2331c0c6 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2E1IS_SysOpsWrite128_5606c3b58f00738a el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2E1IS_SysOpsWrite128_f1e0663ca68347ee el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAAE1IS_SysOpsWrite128_b3b4c6858b271cb2 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAAE1IS_SysOpsWrite128_6f38dc04822d7f72 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE3OS_SysOpsWrite128_0bd4cb2b344ca9a6 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE3OS_SysOpsWrite128_7791c494d2ef59ef el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE3_SysOpsWrite128_adcd898f13a55f9e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE3_SysOpsWrite128_6d1241c816962fe5 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAALE1_SysOpsWrite128_ff6dfd8757e0cbb3 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAALE1_SysOpsWrite128_9ce40ceffd0fb221 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE2OS_SysOpsWrite128_843e0c96a4c62b9d el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE2OS_SysOpsWrite128_a461faf4d3b82a3e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE2_SysOpsWrite128_86fa76bdb392deaa el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE2_SysOpsWrite128_b5df47d526785ddb el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAAE1_SysOpsWrite128_2226e9154de9d452 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAAE1_SysOpsWrite128_9de89135f49c3abe el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2LE1IS_SysOpsWrite128_0a969d7a2aebccaa el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2LE1IS_SysOpsWrite128_ddc96d61f96d402c el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE3_SysOpsWrite128_46537a58be020b54 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE3_SysOpsWrite128_2fd14fc00c09a0fd el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE2_SysOpsWrite128_ad7af3eba7e26934 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE2_SysOpsWrite128_9b47499d61569e08 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2LE1_SysOpsWrite128_2216f4b378e15ea4 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2LE1_SysOpsWrite128_6b2d10467902cb52 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE2IS_SysOpsWrite128_2948c6fb18c42d37 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE2IS_SysOpsWrite128_37a80b444583dcfc el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE1_SysOpsWrite128_f48006a3d9b88992 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE1_SysOpsWrite128_b52389d29991d886 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2E1_SysOpsWrite128_00618fa8e6f5ccba el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2E1_SysOpsWrite128_027f5860c67e4500 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite_not (fun hc => ?_) ?_
  · obtain ⟨hc, -⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hc, -⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨-, hx⟩ := Bool.and_eq_true_iff.mp hc
    have h2 := crnBits_imp crn hx
    rw [beq_iff_eq] at hk; subst hk; simp [h2] at himp
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2E1OS_SysOpsWrite128_27f384221424e41f el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2E1OS_SysOpsWrite128_db7744f725bc7991 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE2IS_SysOpsWrite128_678498d40a585a6e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE2IS_SysOpsWrite128_78fde03af9aaffc2 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE1_SysOpsWrite128_5f40ee04803f7fa0 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE1_SysOpsWrite128_eee3bc60168bedcf el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE3_SysOpsWrite128_da83d084586f123a el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE3_SysOpsWrite128_48fc2e32848138c0 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAALE1IS_SysOpsWrite128_216de9de0e6c2edd el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAALE1IS_SysOpsWrite128_b0040cdc6216868a el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE3OS_SysOpsWrite128_4554dd46823f3440 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE3OS_SysOpsWrite128_49511edcb37be47c el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAAE1_SysOpsWrite128_b6cdb1aa6c90e3df el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAAE1_SysOpsWrite128_221a9e5bd861a7fa el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE2_SysOpsWrite128_cf1b5c7d72a7a1dc el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE2_SysOpsWrite128_6e51a4b4d32de64a el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAAE1OS_SysOpsWrite128_6de8b9b690bdbc23 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAAE1OS_SysOpsWrite128_4d5abc17d7bbb375 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE1IS_SysOpsWrite128_224b4e2dae034d4f el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE1IS_SysOpsWrite128_cf2c532882ecc547 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE2IS_SysOpsWrite128_ed37b404a865a78e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE2IS_SysOpsWrite128_def0db16c10c82b4 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE1_SysOpsWrite128_2afef2540faab1fa el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE1_SysOpsWrite128_269036cb186b79de el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAAE1IS_SysOpsWrite128_e47a2421133341a6 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAAE1IS_SysOpsWrite128_137994942d296964 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE1OS_SysOpsWrite128_1b08f32f781f6c38 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE1OS_SysOpsWrite128_61edb4ff984a675a el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE3OS_SysOpsWrite128_2d1acd5b6076c150 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE3OS_SysOpsWrite128_33932d5a554256a9 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAALE1OS_SysOpsWrite128_4c5726524a6ca4f1 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAALE1OS_SysOpsWrite128_fb31802a92e4d6d3 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAALE1IS_SysOpsWrite128_351b0a0a4456682c el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAALE1IS_SysOpsWrite128_60f538ade9f32bfe el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2LE1OS_SysOpsWrite128_84c03ae163aa7f64 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2LE1OS_SysOpsWrite128_eb8e7b685976ccc1 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE1IS_SysOpsWrite128_e79fa2efd56cba22 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VALE1IS_SysOpsWrite128_b7a50d0df5ca047e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE3_SysOpsWrite128_c37498e172f8a592 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAE3_SysOpsWrite128_66b8dabb6e1234b5 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2E1OS_SysOpsWrite128_65e5b4cfbd986df8 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2E1OS_SysOpsWrite128_7ffb607d8c97e12e el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAAE1OS_SysOpsWrite128_edb83d9ce2a356a5 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAAE1OS_SysOpsWrite128_214fb682d8bbb61c el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE2_SysOpsWrite128_aba1731a5a045759 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE2_SysOpsWrite128_58a5be41d9a1fad2 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAALE1_SysOpsWrite128_af1f37b9406d3bd8 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVAALE1_SysOpsWrite128_23742d31e3585c34 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2LE1OS_SysOpsWrite128_1423ee9208f18247 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RIPAS2LE1OS_SysOpsWrite128_cd88b450d0aae1aa el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE1OS_SysOpsWrite128_4fca314b90574242 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_VAE1OS_SysOpsWrite128_5f990b510a7de734 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE2IS_SysOpsWrite128_6ce0d3b37f2eb132 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE2IS_SysOpsWrite128_f13b8d96621db228 el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2E1IS_SysOpsWrite128_143f65c3f5ba3d9d el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_IPAS2E1IS_SysOpsWrite128_18df36996791819c el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE1_SysOpsWrite128_1ab99e0606965efe el op0 op1 crn op2 crm t t2)) ?_
  refine ps_ite _ (ps_undef hIw
    (Op128.TLBIP_RVALE1_SysOpsWrite128_a58a625d30647a57 el op0 op1 crn op2 crm t t2)) ?_
  exact hU

theorem sysRegRead128_ps (hIw : ∀ v, ExecInvW W sX v → Iw v)
    (op0 op1 crn crm op2 t t2 : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false)
    (hU : Ps W sX Iw E (AArch64_UnallocatedSysRegAccess
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) true t)) :
    Ps W sX Iw E (AArch64_SysRegRead128 op0 op1 crn crm op2 t t2) := by
  unfold AArch64_SysRegRead128
  exact ps_bind_readReg _ fun v => autoGen_sysRegRead128 hIw v.EL _ _ _ _ _ t t2 himp hU

theorem sysRegWrite128_ps (hIw : ∀ v, ExecInvW W sX v → Iw v)
    (op0 op1 crn crm op2 t t2 : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false)
    (hU : Ps W sX Iw E (AArch64_UnallocatedSysRegAccess
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) false t)) :
    Ps W sX Iw E (AArch64_SysRegWrite128 op0 op1 crn crm op2 t t2) := by
  unfold AArch64_SysRegWrite128
  exact ps_bind_readReg _ fun v => autoGen_sysRegWrite128 hIw v.EL _ _ _ _ _ t t2 himp hU

theorem sysInstr128_ps (hIw : ∀ v, ExecInvW W sX v → Iw v)
    (op0 op1 crn crm op2 t t2 : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false)
    (hU : Ps W sX Iw E (AArch64_UnallocatedSysRegAccess
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) false t)) :
    Ps W sX Iw E (AArch64_SysInstr128 op0 op1 crn crm op2 t t2) := by
  unfold AArch64_SysInstr128
  exact ps_bind_readReg _ fun v => autoGen_sysOpsWrite128 hIw v.EL _ _ _ _ _ t t2 himp hU

end IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
