/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrHelpers

public section

/-! `KeepsA64EL0` for `AArch64_AutoGen_SysRegWrite__seg2` and `seg3` handlers. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

open Lean Elab Command in
elab "#ka_msr_msrseg23" : command => do
  let script ← `(Parser.Tactic.tacticSeq| ka_steps_no_unfold)
  let names : Array Name := #[
    `ArmFull.Functions.AFSR0_EL1_SysRegWrite_be844a45265221f7,
    `ArmFull.Functions.AFSR0_EL1_SysRegWrite_bfb8a5c21b8a15cd,
    `ArmFull.Functions.AFSR0_EL3_SysRegWrite_1c6f9ccfd5716ce3,
    `ArmFull.Functions.AFSR1_EL1_SysRegWrite_358d58edce00a180,
    `ArmFull.Functions.AFSR1_EL1_SysRegWrite_57c6bddf9a2482df,
    `ArmFull.Functions.AFSR1_EL2_SysRegWrite_a63eac436b30cded,
    `ArmFull.Functions.AMAIR2_EL2_SysRegWrite_1e7d4e25c1dcc572,
    `ArmFull.Functions.AMAIR2_EL2_SysRegWrite_d6e02923e8c9c534,
    `ArmFull.Functions.APDAKeyLo_EL1_SysRegWrite_0e1165080dd4ea81,
    `ArmFull.Functions.CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32,
    `ArmFull.Functions.CNTHP_CTL_EL2_SysRegWrite_52dddcddc87d9536,
    `ArmFull.Functions.CNTHP_CVAL_EL2_SysRegWrite_52ce6fca4007d2da,
    `ArmFull.Functions.CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b,
    `ArmFull.Functions.CNTHVS_CVAL_EL2_SysRegWrite_5acd4d20ee782a13,
    `ArmFull.Functions.CNTHV_TVAL_EL2_SysRegWrite_6e74ff633c511335,
    `ArmFull.Functions.CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc,
    `ArmFull.Functions.CNTPOFF_EL2_SysRegWrite_daa2a43614202ee5,
    `ArmFull.Functions.CPACR_EL1_SysRegWrite_8a190aadf7d2b08b,
    `ArmFull.Functions.CPACR_EL1_SysRegWrite_c63495641b6492df,
    `ArmFull.Functions.CSSELR_EL1_SysRegWrite_cd9c3d82f382498a,
    `ArmFull.Functions.DLR_EL0_SysRegWrite_7614507cf751cf9d,
    `ArmFull.Functions.ELR_EL1_SysRegWrite_68df116f8fbbefed,
    `ArmFull.Functions.FPEXC32_EL2_SysRegWrite_5a68dce0d934d834,
    `ArmFull.Functions.GPCCR_EL3_SysRegWrite_34a621e690dc851f,
    `ArmFull.Functions.HDFGWTR2_EL2_SysRegWrite_e3193a6400b6a613,
    `ArmFull.Functions.HFGITR2_EL2_SysRegWrite_41576daf42281ba5,
    `ArmFull.Functions.HFGWTR_EL2_SysRegWrite_f913499e5a0813f2,
    `ArmFull.Functions.MAIR2_EL2_SysRegWrite_947c3848493bf9b8,
    `ArmFull.Functions.MAIR2_EL2_SysRegWrite_e772542d41ef21f4,
    `ArmFull.Functions.MAIR_EL3_SysRegWrite_77100e09b4275a77,
    `ArmFull.Functions.MDSCR_EL1_SysRegWrite_77b35d79c41eeb78,
    `ArmFull.Functions.MECID_A0_EL2_SysRegWrite_c9ecd55f732bd0ad,
    `ArmFull.Functions.MECID_P0_EL2_SysRegWrite_e612f6294b4993e5,
    `ArmFull.Functions.MFAR_EL3_SysRegWrite_036c1c3c4a295873,
    `ArmFull.Functions.NZCV_SysRegWrite_a24ec14709a57410,
    `ArmFull.Functions.PFAR_EL2_SysRegWrite_eb19d14238ffe508,
    `ArmFull.Functions.PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_46fa59434268506b,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_97e51861c983d469,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd,
    `ArmFull.Functions.PMINTENSET_EL1_SysRegWrite_fa02a19125e05aaa,
    `ArmFull.Functions.PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b,
    `ArmFull.Functions.PMUSERENR_EL0_SysRegWrite_f23002160e944ca2,
    `ArmFull.Functions.POR_EL1_SysRegWrite_6a2fde2a51f9c6fc,
    `ArmFull.Functions.SCTLR2_EL1_SysRegWrite_42dbeb1a93efc9fe,
    `ArmFull.Functions.SCTLR2_EL1_SysRegWrite_83a6f9f68c57ef4e,
    `ArmFull.Functions.SCTLR2_EL2_SysRegWrite_5e16f7d77f725c0b,
    `ArmFull.Functions.SCTLR_EL3_SysRegWrite_5a24dde2d7f68746,
    `ArmFull.Functions.SMPRI_EL1_SysRegWrite_e2f1d7169c8f876e,
    `ArmFull.Functions.SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944,
    `ArmFull.Functions.SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284,
    `ArmFull.Functions.SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98,
    `ArmFull.Functions.SPSR_EL1_SysRegWrite_f71c6fe811b4fd71,
    `ArmFull.Functions.SPSR_EL2_SysRegWrite_5e3ca78864ff5189,
    `ArmFull.Functions.SPSR_EL2_SysRegWrite_abd009a999e4a431,
    `ArmFull.Functions.SPSR_fiq_SysRegWrite_2563b670f1657883,
    `ArmFull.Functions.SPSR_irq_SysRegWrite_ce481d2491908c8e,
    `ArmFull.Functions.SPSel_SysRegWrite_0f30d004facde41d,
    `ArmFull.Functions.SVCR_SysRegWrite_6af153139ced98f4,
    `ArmFull.Functions.TCR2_EL1_SysRegWrite_8d0ce9228b7cb5c8,
    `ArmFull.Functions.TCR_EL1_SysRegWrite_57810e368d8276c0,
    `ArmFull.Functions.TCR_EL1_SysRegWrite_97ed30db0464410e,
    `ArmFull.Functions.TRFCR_EL2_SysRegWrite_20a366481946c8fe,
    `ArmFull.Functions.TRFCR_EL2_SysRegWrite_75efd6fa24ddc2b7,
    `ArmFull.Functions.VBAR_EL1_SysRegWrite_2545adf6b767cca1,
    `ArmFull.Functions.VSTTBR_EL2_SysRegWrite_313d4b469c28863c,
    `ArmFull.Functions.ACTLR_EL3_SysRegWrite_32865ae0e6068940,
    `ArmFull.Functions.AMAIR_EL2_SysRegWrite_3448b91e0a445f88,
    `ArmFull.Functions.AMAIR_EL2_SysRegWrite_4119e8051bae499e,
    `ArmFull.Functions.AMAIR_EL3_SysRegWrite_31ae559cd6a97a1f,
    `ArmFull.Functions.CNTHCTL_EL2_SysRegWrite_c57f8627acf05dc2,
    `ArmFull.Functions.CNTHCTL_EL2_SysRegWrite_ee82b0f294f84a10,
    `ArmFull.Functions.CNTHPS_CVAL_EL2_SysRegWrite_b8b5a6dbe1e48dd1,
    `ArmFull.Functions.CNTHP_TVAL_EL2_SysRegWrite_7488d8357bdbd8b8,
    `ArmFull.Functions.CNTHVS_TVAL_EL2_SysRegWrite_e71ca762af073cad,
    `ArmFull.Functions.CNTPS_CTL_EL1_SysRegWrite_22bfd6d865a619e7,
    `ArmFull.Functions.CNTV_CTL_EL0_SysRegWrite_18ae5268f90eea09,
    `ArmFull.Functions.DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_0d601db72f451078,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_18462f760618e8fe,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_1c79cf637de59bc4,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_26c799c330f26506,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_2c96fce13ad4bca3,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_3550aa3a97d9acb5,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_3d5a9e41f298edee,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_3fb61300ed3d0b2e,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_5874322f7df6e594,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_6b9bd001fa5472bf,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_8596ad7b1510b4d0,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_99531412fe248a70,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_9a01e4eef27687e1,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_b844eaa7818871c4,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_bbc38f4d76601b93,
    `ArmFull.Functions.DBGWCR_EL1_SysRegWrite_f25a750222e0315f,
    `ArmFull.Functions.ELR_EL3_SysRegWrite_95989f8c3fc9cabc,
    `ArmFull.Functions.ESR_EL3_SysRegWrite_d8e4dd481971160d,
    `ArmFull.Functions.FAR_EL1_SysRegWrite_6ebf0555a014e9a6,
    `ArmFull.Functions.FAR_EL2_SysRegWrite_238df3b108707325,
    `ArmFull.Functions.FAR_EL2_SysRegWrite_81edbabe253f2359,
    `ArmFull.Functions.ICC_CTLR_EL3_SysRegWrite_032d9412ecb7b900,
    `ArmFull.Functions.ICC_IGRPEN1_EL3_SysRegWrite_b957139b0969fa79,
    `ArmFull.Functions.ICC_SRE_EL2_SysRegWrite_84bc0d6cdc7c9072,
    `ArmFull.Functions.ICH_VMCR_EL2_SysRegWrite_dff88313df61ad5f,
    `ArmFull.Functions.IFSR32_EL2_SysRegWrite_a0242d47ef5c27a4,
    `ArmFull.Functions.LORSA_EL1_SysRegWrite_8563a4250c047bc4,
    `ArmFull.Functions.MAIR2_EL1_SysRegWrite_e1a1cf3df97e5908,
    `ArmFull.Functions.MDCR_EL3_SysRegWrite_83616ee112453f2c,
    `ArmFull.Functions.OSDTRRX_EL1_SysRegWrite_8dcacb00f53cccfe,
    `ArmFull.Functions.OSDTRTX_EL1_SysRegWrite_a6594f8c79e7c726,
    `ArmFull.Functions.PFAR_EL1_SysRegWrite_8a0314eb99395480,
    `ArmFull.Functions.PFAR_EL1_SysRegWrite_c90f2cb9855a6dbf,
    `ArmFull.Functions.PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_22af59188966bea5,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_73822ad328f88229,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_9ca8351299928290,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad,
    `ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f,
    `ArmFull.Functions.PMIAR_EL1_SysRegWrite_38536ba4d2786fc7,
    `ArmFull.Functions.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a,
    `ArmFull.Functions.PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b,
    `ArmFull.Functions.PMZR_EL0_SysRegWrite_f0787cf317b2b469,
    `ArmFull.Functions.S2PIR_EL2_SysRegWrite_137a77ca21811a8a,
    `ArmFull.Functions.SCTLR2_EL3_SysRegWrite_78fc138b1a53fb7d,
    `ArmFull.Functions.SCTLR_EL2_SysRegWrite_3de2374320961a12,
    `ArmFull.Functions.SCXTNUM_EL2_SysRegWrite_79fa24deaac0a4f5,
    `ArmFull.Functions.SCXTNUM_EL2_SysRegWrite_a7e8bf366cb42aa8,
    `ArmFull.Functions.SPMACCESSR_EL2_SysRegWrite_5752c6190c2458e4,
    `ArmFull.Functions.SPMCR_EL0_SysRegWrite_869f53f4a7621978,
    `ArmFull.Functions.SPMINTENCLR_EL1_SysRegWrite_26843e073959385e,
    `ArmFull.Functions.SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50,
    `ArmFull.Functions.TPIDR_EL3_SysRegWrite_ea00df52cbaac80c,
    `ArmFull.Functions.TRFCR_EL1_SysRegWrite_cc3bca184cf88f2f,
    `ArmFull.Functions.VPIDR_EL2_SysRegWrite_8d6e5569c8c164cb
  ]
  propGenNames "MsrSeg23" names (mkIdent `IsaWitness.Std.UserView.Decode.KeepsA64EL0)
    (mkIdent `IsaWitness.Std.UserView.Decode.KAAuto) script

#ka_msr_msrseg23

theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg2
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg2 el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg2
  ka_steps_no_unfold
theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg3
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg3 el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg3
  ka_steps_no_unfold

end IsaWitness.Std.UserView.Decode
end
