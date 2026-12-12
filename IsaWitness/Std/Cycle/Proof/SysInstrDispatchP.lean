/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SysInstrPBase
public import IsaWitness.Std.Cycle.Proof.SysInstrUndefA
public import IsaWitness.Std.Cycle.Proof.SysInstrUndefB
public import IsaWitness.Std.Cycle.Proof.SysInstrUndefC
public import IsaWitness.Std.Cycle.Proof.SysInstrUndefD
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken

/-! # SYS dispatch in the error-census form (burn-5, D407)

`autoGen_sysOpsP` / `sysInstrP` restate `SysOpsW.autoGen_sysOpsW_call` / `SysOpsW.sysInstr_call` at `GP`: the 197
Undefined branches (`opsU.*`), GCSSS1 and the unallocated fallback are closed here. GCSPUSHM, the 4 RCTX and the
by-VA cache-maintenance branches are premises, closed in their own modules; DC GVA / GZVA only at their encodings. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.SysOpsU
open IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem autoGen_sysOpsP
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (h01 : op0 = 0b01#2)
    (himp : ((op0 == 0b01#2 || op0 == 0b11#2) && (crn == 0b1011#4 || crn == 0b1111#4)) = false)
    (hg : _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1)
    (hGCSPUSHM : GP W sX (GCSPUSHM_SysOpsWrite_7d31b427953fb1be el op0 op1 crn op2 crm t))
    (hCFP_RCTX : GP W sX (CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1 el op0 op1 crn op2 crm t))
    (hDVP_RCTX : GP W sX (DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c el op0 op1 crn op2 crm t))
    (hCPP_RCTX : GP W sX (CPP_RCTX_SysOpsWrite_40a73711d28892b9 el op0 op1 crn op2 crm t))
    (hDC_CVAC : GP W sX (DC_CVAC_SysOpsWrite_a3e7839db596aa73 el op0 op1 crn op2 crm t))
    (hCOSP_RCTX : GP W sX (COSP_RCTX_SysOpsWrite_575f6b74afb13f3b el op0 op1 crn op2 crm t))
    (hDC_CVADP : GP W sX (DC_CVADP_SysOpsWrite_2fe8e7b346963113 el op0 op1 crn op2 crm t))
    (hDC_CIVAC : GP W sX (DC_CIVAC_SysOpsWrite_aa1291714e4724c8 el op0 op1 crn op2 crm t))
    (hDC_CVAP : GP W sX (DC_CVAP_SysOpsWrite_6979d303ac43aa55 el op0 op1 crn op2 crm t))
    (hDC_ZVA : GP W sX (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm t))
    (hIC_IVAU : GP W sX (IC_IVAU_SysOpsWrite_f40d5c6453a840a5 el op0 op1 crn op2 crm t))
    (hDC_CVAU : GP W sX (DC_CVAU_SysOpsWrite_994be56e554e4f7c el op0 op1 crn op2 crm t))
    (hDC_CGVAC : GP W sX (DC_CGVAC_SysOpsWrite_c31db9a0c232aa17 el op0 op1 crn op2 crm t))
    (hDC_CIGDVAC : GP W sX (DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f el op0 op1 crn op2 crm t))
    (hDC_CGDVADP : GP W sX (DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3 el op0 op1 crn op2 crm t))
    (hDC_CGDVAC : GP W sX (DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3 el op0 op1 crn op2 crm t))
    (hDC_GVA : (((((crm == 0b0100#4) && (crn == 0b0111#4)) && (op0 == 0b01#2)) && (op1 == 0b011#3)) && (op2 == 0b011#3)) = true → GP W sX (DC_GVA_SysOpsWrite_26c60f1734aa9835 el op0 op1 crn op2 crm t))
    (hDC_CGDVAP : GP W sX (DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f el op0 op1 crn op2 crm t))
    (hDC_CIGVAC : GP W sX (DC_CIGVAC_SysOpsWrite_8404661bd642a412 el op0 op1 crn op2 crm t))
    (hDC_CGVADP : GP W sX (DC_CGVADP_SysOpsWrite_6e93030bf0a27352 el op0 op1 crn op2 crm t))
    (hDC_CGVAP : GP W sX (DC_CGVAP_SysOpsWrite_884677eb0934135e el op0 op1 crn op2 crm t))
    (hDC_GZVA : (((((crm == 0b0100#4) && (crn == 0b0111#4)) && (op0 == 0b01#2)) && (op1 == 0b011#3)) && (op2 == 0b100#3)) = true → GP W sX (DC_GZVA_SysOpsWrite_6a4bc458b38a36cd el op0 op1 crn op2 crm t)) :
    GP W sX (AArch64_AutoGen_SysOpsWrite el op0 op1 crn op2 crm t) := by
  obtain ⟨h11, h15⟩ := crn_of_impdef h01 himp
  unfold AArch64_AutoGen_SysOpsWrite
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE3OS_SysOpsWrite_b1a90c282b7de961 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE3OS_SysOpsWrite_1c55c5510bb06701 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAALE1IS_SysOpsWrite_74cf3deb93f9c490 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAALE1IS_SysOpsWrite_210660f1a7d14921 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE1_SysOpsWrite_a60433fa9400576b el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE1_SysOpsWrite_21ea80b02f894ffa el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE3_SysOpsWrite_14a8b6cb081a1329 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE3_SysOpsWrite_c0f76daa7c4a5790 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E0W_SysOpsWrite_5d5981498f3ff63f el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE2OS_SysOpsWrite_5e062a952a34f1d1 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE2OS_SysOpsWrite_9fccdf3bc89cf2de el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAALE1OS_SysOpsWrite_29989c3f4da9352a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAALE1OS_SysOpsWrite_0f5703d12bddab98 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE2OS_SysOpsWrite_36a17e51dcbb19d2 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE2OS_SysOpsWrite_0b11b74e4b3a3cfe el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE1OS_SysOpsWrite_f77553e58265d00e el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE1OS_SysOpsWrite_46e21ce75556305b el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2LE1_SysOpsWrite_78a7997e8d77efab el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2LE1_SysOpsWrite_cf8d18b6c0e5014a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2LE1IS_SysOpsWrite_34cdbedbc256d566 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2LE1IS_SysOpsWrite_73eb52c0eda77b8c el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE1IS_SysOpsWrite_c27f5fb50c845520 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE1IS_SysOpsWrite_4976b291164ac150 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E2R_SysOpsWrite_759b68e4499a5900 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE1IS_SysOpsWrite_2c882bcfeb863fe7 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE1IS_SysOpsWrite_2b703b96d2b79219 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAAE1_SysOpsWrite_acd078309ca68103 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAAE1_SysOpsWrite_801459dbccf15998 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S12E1W_SysOpsWrite_1152e7884348cb33 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hCFP_RCTX ?_
  refine gp_ite hDVP_RCTX ?_
  refine gp_ite (gp_of_undef (opsU.AT_S12E0R_SysOpsWrite_0c5b1bd4a1d08392 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE3_SysOpsWrite_41a4620adcceb248 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE3_SysOpsWrite_de8987d56f578140 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E1RP_SysOpsWrite_597c8bbb547c9cc7 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hCPP_RCTX ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE2IS_SysOpsWrite_ba6a5005f8e50b0a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE2IS_SysOpsWrite_b944414311b6f47e el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE3IS_SysOpsWrite_7257c0dcb24e4a80 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE3IS_SysOpsWrite_879fb376d7b6807d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E1R_SysOpsWrite_efb944f010174dbe el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE1OS_SysOpsWrite_45c25f2a662eaa2a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE1OS_SysOpsWrite_4e52e85810812d01 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CVAC ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE1IS_SysOpsWrite_9c420b123e788777 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE1IS_SysOpsWrite_0978356bc7a2174b el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E1W_SysOpsWrite_97fd2fc3596f8e01 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S12E0W_SysOpsWrite_ebaedef9bc851c96 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E0R_SysOpsWrite_40187a824e445931 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.DC_CIPAPA_SysOpsWrite_bec4067ecaf3ce6b el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE2OS_SysOpsWrite_46b110246aedd461 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE2OS_SysOpsWrite_0ebf53e3aa0f8f7f el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAAE1OS_SysOpsWrite_c9ef60d478317354 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAAE1OS_SysOpsWrite_b1f4b958ef6b7447 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2E1_SysOpsWrite_97895c8e9b4d80f7 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2E1_SysOpsWrite_b3136916ac77cb10 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2E1IS_SysOpsWrite_7f8b016dbe13814c el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2E1IS_SysOpsWrite_f517d8205e0bc7df el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE1_SysOpsWrite_cc74fa175b762bc3 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE1_SysOpsWrite_21535728b556e5b1 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_gcsss1 el op0 op1 crn op2 crm t ht hg) ?_
  refine gp_ite (gp_of_undef (opsU.DC_ISW_SysOpsWrite_d415f7441de61c87 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE1OS_SysOpsWrite_98a393eb5d247245 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE1OS_SysOpsWrite_ea84e7b4286ea314 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE2_SysOpsWrite_b0982ca76d6c7651 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE2_SysOpsWrite_ae783e9b4ab84ab2 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ASIDE1OS_SysOpsWrite_c650faaab3ae9387 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ASIDE1OS_SysOpsWrite_5c902fb0e3a0ba5e el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2LE1IS_SysOpsWrite_9d56cb10a3da298e el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2LE1IS_SysOpsWrite_48fbca66415d71e4 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hCOSP_RCTX ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE2_SysOpsWrite_2fb1c62ae3ec4f94 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE2_SysOpsWrite_2a4e0248c72159b4 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAALE1_SysOpsWrite_a96cfc69a6f87bef el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAALE1_SysOpsWrite_51c1b09ad1bac112 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE1_SysOpsWrite_30eaded0ddf7ab9d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE1_SysOpsWrite_cdcaa8b8b8d87463 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE2IS_SysOpsWrite_16afb405c0e2ea02 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE2IS_SysOpsWrite_f9126da69ce69c19 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE1_SysOpsWrite_ab1d44d851006a7d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE1_SysOpsWrite_df0eae7799136807 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E3W_SysOpsWrite_6d38ab8c7cb15a2d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2E1OS_SysOpsWrite_309d90a600b530a7 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2E1OS_SysOpsWrite_39b2c10069047b39 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CVADP ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAALE1IS_SysOpsWrite_32a7dfc802182d9a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAALE1IS_SysOpsWrite_5a66384446cc9c01 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E2W_SysOpsWrite_f45a5d407163b4bd el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.DC_CIGDPAPA_SysOpsWrite_04c6858387bf2414 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E3R_SysOpsWrite_260837ba334806bd el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.DC_CIPAE_SysOpsWrite_ab72a0dcf6c65302 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE2_SysOpsWrite_23241f5754371907 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE2_SysOpsWrite_ab883e6d7c8e2e48 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2LE1OS_SysOpsWrite_41165e80f36dc5fa el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2LE1OS_SysOpsWrite_f065e8faf0d6b28c el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAAE1_SysOpsWrite_2fa40a87479f02d6 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAAE1_SysOpsWrite_155f359039903b2f el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAALE1_SysOpsWrite_57dbaa0ff0b8fdce el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAALE1_SysOpsWrite_2add4c21d48f4ea4 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE1IS_SysOpsWrite_12cfd4d0d4a6c225 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE1IS_SysOpsWrite_9c213afe5c766789 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.DC_CISW_SysOpsWrite_b065e0cdcdd8276d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE3OS_SysOpsWrite_af6269968bb4ec2c el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE3OS_SysOpsWrite_767bde9c297cce04 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CIVAC ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2E1OS_SysOpsWrite_ed6e64c76758f7a2 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2E1OS_SysOpsWrite_2c91dee891ab3686 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hGCSPUSHM ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAALE1OS_SysOpsWrite_e3ba04498a146810 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAALE1OS_SysOpsWrite_a50e7acf9414f0e5 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2E1_SysOpsWrite_1f3af7628a95cec3 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2E1_SysOpsWrite_49a01b03635148d3 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE3IS_SysOpsWrite_e7bda4e5b52e0dd2 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE3IS_SysOpsWrite_61186878beebdd00 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2LE1_SysOpsWrite_643a317b5666a6f1 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2LE1_SysOpsWrite_360bee3e5adad3b9 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAAE1IS_SysOpsWrite_1ddd15964002c062 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAAE1IS_SysOpsWrite_18faceee87b47845 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE2IS_SysOpsWrite_b0e15fe998e26a14 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE2IS_SysOpsWrite_854ef2fc0be4152d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CVAP ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE3OS_SysOpsWrite_51cc3eac56f81d7f el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE3OS_SysOpsWrite_b68e938dbaed6553 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_ZVA ?_
  refine gp_ite (gp_of_undef (opsU.AT_S12E1R_SysOpsWrite_90c7bc3b4c4e8ad2 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.AT_S1E1WP_SysOpsWrite_56bf9c5f4fdf95fa el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE3IS_SysOpsWrite_dae432255a8b0524 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE3IS_SysOpsWrite_4c94c8515b6e4dd8 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAAE1IS_SysOpsWrite_b0e95e7b2139780d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAAE1IS_SysOpsWrite_c037245209e28a04 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hIC_IVAU ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE3IS_SysOpsWrite_067b7469c1e1bb6d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE3IS_SysOpsWrite_26beb941bc870811 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.DC_CSW_SysOpsWrite_5e3c21c77aa230fd el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.DC_IVAC_SysOpsWrite_9a59a62370daa1c9 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE3OS_SysOpsWrite_bdb9e7fcdda16e82 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE3OS_SysOpsWrite_ac643f4910daad7d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RPALOS_SysOpsWrite_a11d11817d32a6eb el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE3_SysOpsWrite_9115183869722fc4 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVAE3_SysOpsWrite_aa377993d94b4c2a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE2OS_SysOpsWrite_f8b097ac65738708 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE2OS_SysOpsWrite_6f840e706adb25b2 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAAE1OS_SysOpsWrite_c65f7d2b6a47a2f3 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAAE1OS_SysOpsWrite_e3dbcbfec1559aff el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ASIDE1_SysOpsWrite_06d13305aa0971fa el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ASIDE1_SysOpsWrite_43318f45323f6d95 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE2_SysOpsWrite_be8d66432234a830 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE2_SysOpsWrite_a051bc1bccde7cd9 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.DC_CIGDPAE_SysOpsWrite_8bfd8283adbf50a4 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RPAOS_SysOpsWrite_a15697b49d6ed58f el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE2IS_SysOpsWrite_c832bf01bcbc2cc0 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RVALE2IS_SysOpsWrite_ca640565cc2dea92 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE3_SysOpsWrite_6432751b5694bad8 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VALE3_SysOpsWrite_eb6afd5e3f195389 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ASIDE1IS_SysOpsWrite_3a685bcc71f41a1f el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ASIDE1IS_SysOpsWrite_15d557e1f93ce504 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CVAU ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2LE1OS_SysOpsWrite_54085ab636364748 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_RIPAS2LE1OS_SysOpsWrite_d4ca3cdc19ea21bb el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE1OS_SysOpsWrite_8c67238bf7f814e9 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VAE1OS_SysOpsWrite_7d3a74604ad2dbdf el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2E1IS_SysOpsWrite_ccc65f430a044914 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_IPAS2E1IS_SysOpsWrite_4c58dae59e564c5f el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CGVAC ?_
  refine gp_ite (gp_of_undef (opsU.DC_CIGDSW_SysOpsWrite_b520ae0cd5c0ff01 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CIGDVAC ?_
  refine gp_ite hDC_CGDVADP ?_
  refine gp_ite hDC_CGDVAC ?_
  refine gp_ite (gp_of_undef (opsU.DC_IGVAC_SysOpsWrite_79e5a655957681f5 el op0 op1 crn op2 crm t)) ?_
  refine gp_iteC hDC_GVA ?_
  refine gp_ite hDC_CGDVAP ?_
  refine gp_ite (gp_of_undef (opsU.DC_CIGSW_SysOpsWrite_72fc6e114637ba18 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.DC_CGSW_SysOpsWrite_1f93959761278ed4 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CIGVAC ?_
  refine gp_ite (gp_of_undef (opsU.DC_IGDSW_SysOpsWrite_ad0a1d536c426f1f el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CGVADP ?_
  refine gp_ite (gp_of_undef (opsU.DC_CGDSW_SysOpsWrite_928589dc16baf135 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite hDC_CGVAP ?_
  refine gp_iteC hDC_GZVA ?_
  refine gp_ite (gp_of_undef (opsU.DC_IGSW_SysOpsWrite_b40e0b982eab4603 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.DC_IGDVAC_SysOpsWrite_2b2dc8b1efa4218a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE2IS_SysOpsWrite_710719471e64d3ba el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE2IS_SysOpsWrite_8a96112ff6953240 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_PAALL_SysOpsWrite_30c81768c02bd90b el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.BRB_IALL_SysOpsWrite_dd273770082db6a6 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE3_SysOpsWrite_f67a5db4b11c6ca5 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE3_SysOpsWrite_154b769b60a9a83a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLE1IS_SysOpsWrite_8653d883f8306258 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLE1IS_SysOpsWrite_b92e6f7b045bcd26 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE2_SysOpsWrite_e9f6ac4ef52598b3 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE2_SysOpsWrite_6a07d2a37a89d31f el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.GCSPOPX_SysOpsWrite_f5624b6324bc7c49 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE1IS_SysOpsWrite_549e403ce92161b6 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE1IS_SysOpsWrite_03d7588893774850 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.GCSPOPCX_SysOpsWrite_8b33b35a7177cc05 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLS12E1OS_SysOpsWrite_1c9b124b11d1cf42 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLS12E1OS_SysOpsWrite_98d1faaee38ba3a7 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLE1OS_SysOpsWrite_71ae489ebaf642d0 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLE1OS_SysOpsWrite_9b7b764d81828e24 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE1_SysOpsWrite_b217b426d8c641ae el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE1_SysOpsWrite_23dd50d9423d8d4d el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE2OS_SysOpsWrite_b46584bc29297df9 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE2OS_SysOpsWrite_1134fdc29a86072a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLE1_SysOpsWrite_d94c690b16646ffd el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLE1_SysOpsWrite_bcd60b78fb7e2b4a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE3IS_SysOpsWrite_f68dcd86f3998afd el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE3IS_SysOpsWrite_95e13b1ef487429e el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.GCSPUSHX_SysOpsWrite_c023a281d843c45a el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE1OS_SysOpsWrite_a4cd3a06ce23d819 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE1OS_SysOpsWrite_614f5311238ca5e2 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.BRB_INJ_SysOpsWrite_9a0dba3ea5bd7523 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.IC_IALLUIS_SysOpsWrite_3eb8cc845c2f9444 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLS12E1_SysOpsWrite_04d7802e0a5bffbf el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLS12E1_SysOpsWrite_252a42c486a42c51 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLS12E1IS_SysOpsWrite_3dfe7b46e2ce9676 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_VMALLS12E1IS_SysOpsWrite_94de5730f49bdd76 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_PAALLOS_SysOpsWrite_b02935bd045e4472 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.IC_IALLU_SysOpsWrite_11cf556c15dd6d58 el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE3OS_SysOpsWrite_7d60d9e9832a86fc el op0 op1 crn op2 crm t)) ?_
  refine gp_ite (gp_of_undef (opsU.TLBI_ALLE3OS_SysOpsWrite_f5180bd2c6904111 el op0 op1 crn op2 crm t)) ?_
  exact gp_unalloc op0 op1 crn op2 crm t h11 h15

/-- **`AArch64_SysInstr` at EL0, call level**: the PSTATE read, then the dispatch. -/
theorem sysInstrP
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (h01 : integer_subrange op0 1 0 = 0b01#2)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false)
    (hg : _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1)
    (hGCSPUSHM : ∀ el, GP W sX (GCSPUSHM_SysOpsWrite_7d31b427953fb1be el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hCFP_RCTX : ∀ el, GP W sX (CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDVP_RCTX : ∀ el, GP W sX (DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hCPP_RCTX : ∀ el, GP W sX (CPP_RCTX_SysOpsWrite_40a73711d28892b9 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CVAC : ∀ el, GP W sX (DC_CVAC_SysOpsWrite_a3e7839db596aa73 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hCOSP_RCTX : ∀ el, GP W sX (COSP_RCTX_SysOpsWrite_575f6b74afb13f3b el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CVADP : ∀ el, GP W sX (DC_CVADP_SysOpsWrite_2fe8e7b346963113 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CIVAC : ∀ el, GP W sX (DC_CIVAC_SysOpsWrite_aa1291714e4724c8 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CVAP : ∀ el, GP W sX (DC_CVAP_SysOpsWrite_6979d303ac43aa55 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_ZVA : ∀ el, GP W sX (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hIC_IVAU : ∀ el, GP W sX (IC_IVAU_SysOpsWrite_f40d5c6453a840a5 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CVAU : ∀ el, GP W sX (DC_CVAU_SysOpsWrite_994be56e554e4f7c el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CGVAC : ∀ el, GP W sX (DC_CGVAC_SysOpsWrite_c31db9a0c232aa17 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CIGDVAC : ∀ el, GP W sX (DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CGDVADP : ∀ el, GP W sX (DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CGDVAC : ∀ el, GP W sX (DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_GVA : (((((integer_subrange crm 3 0 == 0b0100#4) && (integer_subrange crn 3 0 == 0b0111#4)) && (integer_subrange op0 1 0 == 0b01#2)) && (integer_subrange op1 2 0 == 0b011#3)) && (integer_subrange op2 2 0 == 0b011#3)) = true → ∀ el, GP W sX (DC_GVA_SysOpsWrite_26c60f1734aa9835 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CGDVAP : ∀ el, GP W sX (DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CIGVAC : ∀ el, GP W sX (DC_CIGVAC_SysOpsWrite_8404661bd642a412 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CGVADP : ∀ el, GP W sX (DC_CGVADP_SysOpsWrite_6e93030bf0a27352 el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_CGVAP : ∀ el, GP W sX (DC_CGVAP_SysOpsWrite_884677eb0934135e el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDC_GZVA : (((((integer_subrange crm 3 0 == 0b0100#4) && (integer_subrange crn 3 0 == 0b0111#4)) && (integer_subrange op0 1 0 == 0b01#2)) && (integer_subrange op1 2 0 == 0b011#3)) && (integer_subrange op2 2 0 == 0b100#3)) = true → ∀ el, GP W sX (DC_GZVA_SysOpsWrite_6a4bc458b38a36cd el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t)) :
    GP W sX (AArch64_SysInstr op0 op1 crn crm op2 t) := fun s hs => by
  unfold AArch64_SysInstr
  refine runOK2_bind_ok' rfl ?_
  exact autoGen_sysOpsP _ _ _ _ _ _ t ht h01 himp hg (hGCSPUSHM _)
    (hCFP_RCTX _)
    (hDVP_RCTX _)
    (hCPP_RCTX _)
    (hDC_CVAC _)
    (hCOSP_RCTX _)
    (hDC_CVADP _)
    (hDC_CIVAC _)
    (hDC_CVAP _)
    (hDC_ZVA _)
    (hIC_IVAU _)
    (hDC_CVAU _)
    (hDC_CGVAC _)
    (hDC_CIGDVAC _)
    (hDC_CGDVADP _)
    (hDC_CGDVAC _)
    (fun h => hDC_GVA h _)
    (hDC_CGDVAP _)
    (hDC_CIGVAC _)
    (hDC_CGVADP _)
    (hDC_CGVAP _)
    (fun h => hDC_GZVA h _)
    _ hs

end

end IsaWitness.Std.Cycle.Proof.SysOpsU
