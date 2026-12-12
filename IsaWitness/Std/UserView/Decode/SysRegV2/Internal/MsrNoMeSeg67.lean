/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMEUnalloc
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeME
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMELeaves
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMEUnalloc
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite08
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite09
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite10
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite11
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite12
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeSeg67P1
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeSeg67P2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeSeg67P3
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeSeg67P4
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeSeg67P5

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem kseg_sysRegWrite_seg6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegWrite__seg6 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg6
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_0923dbc89132e313_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_c10f27e36cfd4438_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_f6918a05ffc46bd6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCR_EL0_SysRegWrite_6a9019dd97aa8af1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMUSERENR_EL0_SysRegWrite_048ed8e6dc551988_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_15f530ac1097257c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_3a4a4f972b395f75 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_f744e58350c3c492 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_6269036dfbd59a24 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_7e132038a6af9b7c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_017c244c296ed80f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_f55a7574a9b217fe el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_ed2615d4120abbd7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_622d8153064a03a6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMBPTR_EL1_SysRegWrite_2410b0966d5ddbf7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSFCR_EL1_SysRegWrite_a5237420ae2ed681_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSIRR_EL1_SysRegWrite_abca87d9ccb14a13_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSICR_EL1_SysRegWrite_de6d86a26e6231b5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSDSFR_EL1_SysRegWrite_901911a3c277ed48_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSEVFR_EL1_SysRegWrite_6c21e3dccd48ac4c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMBLIMITR_EL1_SysRegWrite_9f8902df06f4b415_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMBSR_EL1_SysRegWrite_0ff3921bb4e54efe_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSCR_EL2_SysRegWrite_7385521905c06717_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSCR_EL2_SysRegWrite_f1e32220b80ae0a4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSCR_EL1_SysRegWrite_fdb38cc2774305af_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSNEVFR_EL1_SysRegWrite_0f72514b1c6d06c6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSLATFR_EL1_SysRegWrite_6af1adf09fbb97a5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VDISR_EL2_SysRegWrite_d4de228de4dce7ee_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VDISR_EL2_SysRegWrite_22757a602e967277_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXADDR_EL1_SysRegWrite_279c161c3f15ad75_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXMISC0_EL1_SysRegWrite_58590d278dd5aa2a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXPFGCDN_EL1_SysRegWrite_0c8c2a0a68bbf725_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERRSELR_EL1_SysRegWrite_91762c9f88299554_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXMISC1_EL1_SysRegWrite_93405d7656da2145_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXCTLR_EL1_SysRegWrite_906c95adeb6439bf_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXSTATUS_EL1_SysRegWrite_1a78a129cb7959a2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXMISC3_EL1_SysRegWrite_cdfbf138332e928b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXMISC2_EL1_SysRegWrite_f9de127bf1e8564c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VSESR_EL2_SysRegWrite_9e724bce6c5a8288_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXPFGCTL_EL1_SysRegWrite_19ab79f4cbeee79c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBCR_EL2_SysRegWrite_0f11184bdbd7fffd_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBCR_EL2_SysRegWrite_df7df73141024675_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBSRCINJ_EL1_SysRegWrite_68622081934254f0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBTS_EL1_SysRegWrite_377bbfb5528b4be3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBFCR_EL1_SysRegWrite_feda6cd6c387772e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBINFINJ_EL1_SysRegWrite_9211713f1bfc2916_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBCR_EL1_SysRegWrite_bacf32e45cccac33_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBTGTINJ_EL1_SysRegWrite_3fc8f3855af3c754_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL3_SysRegWrite_2c3789955c87eb01_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL1_SysRegWrite_f94f037e4dc25b54_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL1_SysRegWrite_12e427956c7e46df_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSCR_EL3_SysRegWrite_7d39fd6ab827245b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSCR_EL1_SysRegWrite_59dd068f82662ce4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  exact kseg_pure_true

theorem kse_sysRegWrite_seg7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (hop0 : op0 = 2#2 ∨ op0 = 3#2) (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AArch64_AutoGen_SysRegWrite__seg7 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg7
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSCR_EL1_SysRegWrite_f74f83dd6c534093_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL2_SysRegWrite_f0fb2104021e0393_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSCR_EL2_SysRegWrite_69ee046b6f0cd4a2_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSCRE0_EL1_SysRegWrite_23a06c4b91079e78_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL0_SysRegWrite_5641ca6b298c3087_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.PAR_EL1_SysRegWrite_0aa8c34fdfcc39e2_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.RCWSMASK_EL1_SysRegWrite_ac52083fadb4f430_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR1_EL1_SysRegWrite_949dc27ace2a7dbe_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR1_EL1_SysRegWrite_4d156e352c93f29e_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR0_EL2_SysRegWrite_6f2504a3aff125cc_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR0_EL2_SysRegWrite_4eaec85b078ecd3b_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.VTTBR_EL2_SysRegWrite_e5049cda9fc04134_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR0_EL1_SysRegWrite_1418275ded3dcceb_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52 el op0 op1 CRn op2 CRm t ht0 ht31) fun hnot_s3 => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.RCWMASK_EL1_SysRegWrite_41a34d24e689c9c2_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR1_EL2_SysRegWrite_2b203badd6cd49c7_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_unallocatedSysRegAccess_write op0 op1 CRn op2 CRm t ht0 ht31 ?_
  intro ⟨ho, hc⟩
  have ho3 : op0 = 3#2 := by rcases hop0 with h | h <;> rcases ho with h' | h' <;> first | exact h | exact h' | (subst h; exact absurd h' (by decide))
  apply hnot_s3
  rcases hc with hc | hc <;> (subst ho3; subst hc; decide)


end IsaWitness.Std.UserView.Decode.V2
end
