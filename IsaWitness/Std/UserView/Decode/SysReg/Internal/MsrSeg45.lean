/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrHelpers

public section

/-! `KeepsA64EL0` for `AArch64_AutoGen_SysRegWrite__seg4` and `seg5` handlers. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

open Lean Elab Command in
elab "#ka_msr_msrseg45" : command => do
  let script ← `(Parser.Tactic.tacticSeq| ka_steps_no_unfold)
  let names : Array Name := #[
    `ArmFull.Functions.AFSR1_EL3_SysRegWrite_9124b1facd539906,
    `ArmFull.Functions.AMAIR2_EL3_SysRegWrite_2519753087e4450a,
    `ArmFull.Functions.AMAIR_EL1_SysRegWrite_88ac7594e16a57fe,
    `ArmFull.Functions.APDAKeyHi_EL1_SysRegWrite_9127291587c7ea6e,
    `ArmFull.Functions.APDBKeyHi_EL1_SysRegWrite_dcaaae97706e7922,
    `ArmFull.Functions.APGAKeyHi_EL1_SysRegWrite_5d36b28ead1bb298,
    `ArmFull.Functions.APGAKeyLo_EL1_SysRegWrite_8f5946d931efbfec,
    `ArmFull.Functions.APIAKeyHi_EL1_SysRegWrite_dd50986e83c65aba,
    `ArmFull.Functions.APIBKeyLo_EL1_SysRegWrite_7cc3f2a575353b80,
    `ArmFull.Functions.CNTHPS_TVAL_EL2_SysRegWrite_f57d636a80644cd9,
    `ArmFull.Functions.CNTKCTL_EL1_SysRegWrite_b6b89671d5078ba5,
    `ArmFull.Functions.CNTPS_CVAL_EL1_SysRegWrite_0efe14958ca47dee,
    `ArmFull.Functions.CNTPS_TVAL_EL1_SysRegWrite_fed363b581c49e0d,
    `ArmFull.Functions.CNTP_CVAL_EL0_SysRegWrite_226b60eb1c89b722,
    `ArmFull.Functions.CNTV_CVAL_EL0_SysRegWrite_ad2fa653919bf7cc,
    `ArmFull.Functions.CPTR_EL2_SysRegWrite_26c85eb30bcb8d19,
    `ArmFull.Functions.CPTR_EL3_SysRegWrite_3835d83d048c2034,
    `ArmFull.Functions.DACR32_EL2_SysRegWrite_94b89018206732e0,
    `ArmFull.Functions.DBGDTR_EL0_SysRegWrite_a660c15660434176,
    `ArmFull.Functions.DBGPRCR_EL1_SysRegWrite_61b4445159bc717f,
    `ArmFull.Functions.DBGVCR32_EL2_SysRegWrite_2027ba18d0bb0f7c,
    `ArmFull.Functions.DIT_SysRegWrite_cb82290c1722296d,
    `ArmFull.Functions.HACR_EL2_SysRegWrite_a6347b2f3c503b39,
    `ArmFull.Functions.HCRX_EL2_SysRegWrite_e32bbb7de8dc8ae3,
    `ArmFull.Functions.HDFGRTR2_EL2_SysRegWrite_43901f5d0ed8f1ff,
    `ArmFull.Functions.HDFGWTR_EL2_SysRegWrite_5484cb7bd2cd2662,
    `ArmFull.Functions.HFGRTR2_EL2_SysRegWrite_31d517272a11cc63,
    `ArmFull.Functions.HFGRTR_EL2_SysRegWrite_fa73b98f16c9efee,
    `ArmFull.Functions.HFGWTR2_EL2_SysRegWrite_9115a08ec76ef20a,
    `ArmFull.Functions.HPFAR_EL2_SysRegWrite_cc86ce0a0fcde19a,
    `ArmFull.Functions.ICC_ASGI1R_EL1_SysRegWrite_588d10b57224783c,
    `ArmFull.Functions.ICC_IGRPEN0_EL1_SysRegWrite_dcea5bb07e468846,
    `ArmFull.Functions.ICC_SGI1R_EL1_SysRegWrite_bd688469b6075cd1,
    `ArmFull.Functions.ICC_SRE_EL3_SysRegWrite_b650b212ede313fc,
    `ArmFull.Functions.ICH_HCR_EL2_SysRegWrite_d09a9dfdfbf35716,
    `ArmFull.Functions.ICV_EOIR0_EL1_SysRegWrite_4d99677932f49dc7,
    `ArmFull.Functions.LORC_EL1_SysRegWrite_266317162c3d113d,
    `ArmFull.Functions.LORN_EL1_SysRegWrite_8a9df4ed50885fe4,
    `ArmFull.Functions.MAIR2_EL3_SysRegWrite_47b59b09cadb288b,
    `ArmFull.Functions.MAIR_EL2_SysRegWrite_c3f5f844df66ccc8,
    `ArmFull.Functions.MDCR_EL2_SysRegWrite_b68bb751a2e2a82d,
    `ArmFull.Functions.MDSELR_EL1_SysRegWrite_96ef452973a846b6,
    `ArmFull.Functions.MECID_A1_EL2_SysRegWrite_bc98456a1287bbce,
    `ArmFull.Functions.MECID_P1_EL2_SysRegWrite_3807276157365bf3,
    `ArmFull.Functions.OSECCR_EL1_SysRegWrite_e6c17a3df51100b5,
    `ArmFull.Functions.PIRE0_EL2_SysRegWrite_13593dc3e37a5186,
    `ArmFull.Functions.PIRE0_EL2_SysRegWrite_8aee2c676081a490,
    `ArmFull.Functions.PIR_EL1_SysRegWrite_1431f0a180293b57,
    `ArmFull.Functions.PIR_EL1_SysRegWrite_da3aa8710c2ede05,
    `ArmFull.Functions.PIR_EL2_SysRegWrite_7db7df9a9032c95e,
    `ArmFull.Functions.PMCNTENCLR_EL0_SysRegWrite_a090684957c3346b,
    `ArmFull.Functions.PMCR_EL0_SysRegWrite_2f94c2f617db2cff,
    `ArmFull.Functions.PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534,
    `ArmFull.Functions.POR_EL0_SysRegWrite_ebaa371431c9b104,
    `ArmFull.Functions.RMR_EL3_SysRegWrite_d2303115883d7964,
    `ArmFull.Functions.S2POR_EL1_SysRegWrite_9557ee7f2cc1821f,
    `ArmFull.Functions.SCR_EL3_SysRegWrite_b664c319973b52d6,
    `ArmFull.Functions.SCXTNUM_EL0_SysRegWrite_9142402a828d0db8,
    `ArmFull.Functions.SCXTNUM_EL1_SysRegWrite_2b6dcbac83d50af9,
    `ArmFull.Functions.SCXTNUM_EL3_SysRegWrite_5070eac7134cb9ba,
    `ArmFull.Functions.SDER32_EL3_SysRegWrite_b1dc0570bf04f2cb,
    `ArmFull.Functions.SMPRIMAP_EL2_SysRegWrite_910f2a82defe4998,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_00cca0c3f5f0c589,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_07ced952b9f9c26f,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_08629c5414f88eb2,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_10b130ab758fd16f,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_27dc77fd10e2aefe,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_2ea680a33713cf5f,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_3653857cd3f8b570,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_4e419851d7f8c37f,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_5ea3d20a15000ec4,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_73acab900a26c809,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_824f3bcfe3c44081,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_8ab800439a780c49,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_9c9ce3a923ecf708,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_b2918213479c6eeb,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_be305c61a9d21074,
    `ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_e5c1db8ac0393d51,
    `ArmFull.Functions.SPMINTENSET_EL1_SysRegWrite_9368dd5ceffac1da,
    `ArmFull.Functions.SPMSELR_EL0_SysRegWrite_3811b80bc21b4614,
    `ArmFull.Functions.SPSR_EL3_SysRegWrite_456470f5b76b34d3,
    `ArmFull.Functions.SPSR_und_SysRegWrite_684160009ec60b5e,
    `ArmFull.Functions.SP_EL0_SysRegWrite_eb3954d261630177,
    `ArmFull.Functions.SP_EL1_SysRegWrite_ef3afaab001d7071,
    `ArmFull.Functions.SSBS_SysRegWrite_9913e9eaee3498e8,
    `ArmFull.Functions.TCR_EL2_SysRegWrite_6c45c215eb6ac9ec,
    `ArmFull.Functions.TPIDR2_EL0_SysRegWrite_6f661a4b0c2ce1c0,
    `ArmFull.Functions.TPIDRRO_EL0_SysRegWrite_7203698352c87d5e,
    `ArmFull.Functions.TPIDR_EL0_SysRegWrite_0cc7097850c46a2a,
    `ArmFull.Functions.UAO_SysRegWrite_3265e241e210a049,
    `ArmFull.Functions.VBAR_EL3_SysRegWrite_a4ea3bd6f4a6393d,
    `ArmFull.Functions.VMECID_P_EL2_SysRegWrite_b0549714107a13fc,
    `ArmFull.Functions.VMPIDR_EL2_SysRegWrite_652dff4d193b16d2,
    `ArmFull.Functions.AFSR0_EL2_SysRegWrite_1b5a40d7cb8265ce,
    `ArmFull.Functions.AMAIR2_EL1_SysRegWrite_15a11ef20a82181c,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_2bb86c4004ef9258,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_2cb2cddc132a8d44,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_3743486d55da4508,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_44cf3260f4372341,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_4a152435dd65137a,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_5139d9a03c76c81b,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_59bacd045e260141,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_6bd5d306c662d714,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_887d0ce81624d210,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_909b4a89534d73e1,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_9193b8497c20a5ba,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_cef156af264e97db,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_d8f3e0edb71c094d,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_e45e9615b0ec1e8a,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b,
    `ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_31c0cdbd9c1a5aa3,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_4c087411a832c41e,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_74ccc6eecceec9f9,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_a45d1ca97a349f4b,
    `ArmFull.Functions.APDBKeyLo_EL1_SysRegWrite_e5f3a17864e0bd24,
    `ArmFull.Functions.CNTHV_CTL_EL2_SysRegWrite_33f75e4b41646088,
    `ArmFull.Functions.CNTV_TVAL_EL0_SysRegWrite_1d3b2670e7bc3a02,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_01d1bc9e52696bd3,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_0ffea2b5aaa11a7e,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_29714f88a060e4b6,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_55cdacc69a298806,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_5c1b36bf1cfddcd3,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_852dfd64d8177f24,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_937d9c663e9c5fac,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_b07af68aa09a25a4,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_b6b7620b2590b0ed,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_bdc011d5eec3120d,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_bfd9ab96b75f8397,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_d66d369f6bf3258b,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_d9115397654925c1,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_de9cae5804e73d5d,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_fd95b8925256c672,
    `ArmFull.Functions.DBGBVR_EL1_SysRegWrite_ff943c25599ed8a6,
    `ArmFull.Functions.DBGCLAIMCLR_EL1_SysRegWrite_9e17f03f8d2d5748,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_0e74b22895679043,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_11bcd12fdb930549,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_1e44505a2360dca7,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_1fb1fea2e690a0e3,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_23079da74592c125,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_4c12a1266354ed31,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_5c185ce0c31c928c,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_7c615d5af77d3ffb,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_91254f0a6285bce0,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_9a9c86f74847526f,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_b09d023fdf3ab695,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_c2a564a92621de17,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_c31d1fb9ddb2a17a,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_e3e0a8c119a9f320,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_f3a1e531b8f544ee,
    `ArmFull.Functions.DBGWVR_EL1_SysRegWrite_fdd8c8e27256c2b3,
    `ArmFull.Functions.GCR_EL1_SysRegWrite_f456e3e42b53d94b,
    `ArmFull.Functions.LOREA_EL1_SysRegWrite_12823f1415052a0d,
    `ArmFull.Functions.MPAM0_EL1_SysRegWrite_20837bf9c61cd88e,
    `ArmFull.Functions.MPAM1_EL1_SysRegWrite_6fc49ea36a62b2f9,
    `ArmFull.Functions.MPAM2_EL2_SysRegWrite_00c9bb10273a16c2,
    `ArmFull.Functions.MPAM2_EL2_SysRegWrite_50b38ada04e4d75f,
    `ArmFull.Functions.MPAM3_EL3_SysRegWrite_350da3ad09fd23ed,
    `ArmFull.Functions.MPAMHCR_EL2_SysRegWrite_f33f1b3939841d4d,
    `ArmFull.Functions.MPAMSM_EL1_SysRegWrite_2a763b1f04834a78,
    `ArmFull.Functions.MPAMVPM0_EL2_SysRegWrite_207148c31e856fe4,
    `ArmFull.Functions.MPAMVPM1_EL2_SysRegWrite_b3375ea335a1385f,
    `ArmFull.Functions.MPAMVPM2_EL2_SysRegWrite_8d820331d39fc415,
    `ArmFull.Functions.MPAMVPM3_EL2_SysRegWrite_021494dfdc0c0bfb,
    `ArmFull.Functions.MPAMVPM4_EL2_SysRegWrite_b24395e23de9de27,
    `ArmFull.Functions.MPAMVPM5_EL2_SysRegWrite_6fb2fa1ed08eede5,
    `ArmFull.Functions.MPAMVPM6_EL2_SysRegWrite_f9f217fcedaa8488,
    `ArmFull.Functions.MPAMVPM7_EL2_SysRegWrite_4cef9a0deb73daae,
    `ArmFull.Functions.MPAMVPMV_EL2_SysRegWrite_b8922db9c7895ed5,
    `ArmFull.Functions.PIRE0_EL1_SysRegWrite_40d0f1452720482a,
    `ArmFull.Functions.RGSR_EL1_SysRegWrite_bd35adfccbaf05b5,
    `ArmFull.Functions.SMCR_EL1_SysRegWrite_2f584a7beafe4537,
    `ArmFull.Functions.SMCR_EL1_SysRegWrite_8e1c739345d9c5c4,
    `ArmFull.Functions.SMCR_EL2_SysRegWrite_89c07e726ee82646,
    `ArmFull.Functions.SMCR_EL3_SysRegWrite_f161cc4d183ca3de,
    `ArmFull.Functions.SPMACCESSR_EL3_SysRegWrite_01596d02a5af2d0d,
    `ArmFull.Functions.TCO_SysRegWrite_ad1525aaa3fbe60d,
    `ArmFull.Functions.TFSRE0_EL1_SysRegWrite_c83d8537b51ba0c0,
    `ArmFull.Functions.TFSR_EL1_SysRegWrite_ff5023e822575c45,
    `ArmFull.Functions.TFSR_EL2_SysRegWrite_0de052c6a803cdd2,
    `ArmFull.Functions.TFSR_EL2_SysRegWrite_e50f9758a2aeae18,
    `ArmFull.Functions.TFSR_EL3_SysRegWrite_f3f90e5ae77101da,
    `ArmFull.Functions.ZCR_EL1_SysRegWrite_28a1dc91762b9c5d,
    `ArmFull.Functions.ZCR_EL1_SysRegWrite_8900d1c129d0830f,
    `ArmFull.Functions.ZCR_EL2_SysRegWrite_bd0a9b879ec59921,
    `ArmFull.Functions.ZCR_EL3_SysRegWrite_8b6f2f3c0ab9da70
  ]
  propGenNames "MsrSeg45" names (mkIdent `IsaWitness.Std.UserView.Decode.KeepsA64EL0)
    (mkIdent `IsaWitness.Std.UserView.Decode.KAAuto) script

#ka_msr_msrseg45

theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg4
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg4 el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg4
  ka_steps_no_unfold
theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5 el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5
  ka_steps_no_unfold

end IsaWitness.Std.UserView.Decode
end
