/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.Immediate
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedInstruction00
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedInstruction01
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedInstruction02
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedInstruction03
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedInstruction04
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedInstruction05
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedInstruction06

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.System
namespace IsaWitness.Std.UserView.Decode
open SystemEl0Undefined
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private abbrev Key := BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3

private def fieldsAt (key : Key) (rt : BitVec 5) : Sys.Fields :=
  ⟨key.1, key.2.1, key.2.2.1, key.2.2.2, rt⟩

private structure UndefinedRow where
  key : Key
  reject : ∀ (rt : BitVec 5) (s : State), s.regs.PSTATE.EL = 0#2 →
    Sys.execute (fieldsAt key rt) s = .error (.User (.Error_Undefined ())) s

private def undefinedRows0 : List UndefinedRow := [
  ⟨(6#3, 8#4, 1#4, 1#3), fun rt s el =>
    TLBI_VAE3OS_SysOpsWrite_b1a90c282b7de961_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 1#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 3#4, 7#3), fun rt s el =>
    TLBI_VAALE1IS_SysOpsWrite_74cf3deb93f9c490_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 7#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 3#4, 7#3), fun rt s el =>
    TLBI_VAALE1IS_SysOpsWrite_210660f1a7d14921_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 7#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 7#4, 5#3), fun rt s el =>
    TLBI_VALE1_SysOpsWrite_a60433fa9400576b_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 5#3 7#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 6#4, 5#3), fun rt s el =>
    TLBI_RVALE3_SysOpsWrite_14a8b6cb081a1329_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 5#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 8#4, 3#3), fun rt s el =>
    AT_S1E0W_SysOpsWrite_5d5981498f3ff63f_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 3#3 8#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 1#4, 5#3), fun rt s el =>
    TLBI_VALE2OS_SysOpsWrite_5e062a952a34f1d1_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 5#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 1#4, 7#3), fun rt s el =>
    TLBI_VAALE1OS_SysOpsWrite_29989c3f4da9352a_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 7#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 7#4, 1#3), fun rt s el =>
    TLBI_VAE2_SysOpsWrite_23241f5754371907_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 1#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 4#4, 4#3), fun rt s el =>
    TLBI_IPAS2LE1OS_SysOpsWrite_41165e80f36dc5fa_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 4#3 4#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 7#4, 3#3), fun rt s el =>
    TLBI_VAAE1_SysOpsWrite_2fa40a87479f02d6_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 3#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 6#4, 7#3), fun rt s el =>
    TLBI_RVAALE1_SysOpsWrite_57dbaa0ff0b8fdce_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 7#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 2#4, 5#3), fun rt s el =>
    TLBI_RVALE1IS_SysOpsWrite_12cfd4d0d4a6c225_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 5#3 2#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 14#4, 2#3), fun rt s el =>
    DC_CISW_SysOpsWrite_b065e0cdcdd8276d_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 2#3 14#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 1#4, 5#3), fun rt s el =>
    TLBI_VALE3OS_SysOpsWrite_af6269968bb4ec2c_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 5#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 4#4, 3#3), fun rt s el =>
    TLBI_RIPAS2E1OS_SysOpsWrite_ed6e64c76758f7a2_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 3#3 4#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 5#4, 7#3), fun rt s el =>
    TLBI_RVAALE1OS_SysOpsWrite_e3ba04498a146810_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 7#3 5#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 4#4, 2#3), fun rt s el =>
    TLBI_RIPAS2E1_SysOpsWrite_1f3af7628a95cec3_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 2#3 4#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 2#4, 1#3), fun rt s el =>
    TLBI_RVAE3IS_SysOpsWrite_e7bda4e5b52e0dd2_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 1#3 2#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 4#4, 6#3), fun rt s el =>
    TLBI_RIPAS2LE1_SysOpsWrite_643a317b5666a6f1_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 6#3 4#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 2#4, 3#3), fun rt s el =>
    TLBI_RVAAE1IS_SysOpsWrite_1ddd15964002c062_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 3#3 2#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 3#4, 5#3), fun rt s el =>
    TLBI_VALE2IS_SysOpsWrite_b0e15fe998e26a14_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 5#3 3#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 5#4, 1#3), fun rt s el =>
    TLBI_RVAE3OS_SysOpsWrite_51cc3eac56f81d7f_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 1#3 5#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 7#4, 0#3), fun rt s el =>
    TLBI_ALLE2_SysOpsWrite_e9f6ac4ef52598b3_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 0#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 7#4, 6#3), fun rt s el =>
    GCSPOPX_SysOpsWrite_f5624b6324bc7c49_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 6#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 3#4, 4#3), fun rt s el =>
    TLBI_ALLE1IS_SysOpsWrite_549e403ce92161b6_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 4#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 7#4, 5#3), fun rt s el =>
    GCSPOPCX_SysOpsWrite_8b33b35a7177cc05_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 5#3 7#4 rt.toNat s el⟩
]

private def undefinedRows1 : List UndefinedRow := [
  ⟨(4#3, 8#4, 1#4, 6#3), fun rt s el =>
    TLBI_VMALLS12E1OS_SysOpsWrite_1c9b124b11d1cf42_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 6#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 1#4, 0#3), fun rt s el =>
    TLBI_VMALLE1OS_SysOpsWrite_71ae489ebaf642d0_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 0#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 7#4, 4#3), fun rt s el =>
    TLBI_ALLE1_SysOpsWrite_b217b426d8c641ae_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 4#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 1#4, 0#3), fun rt s el =>
    TLBI_ALLE2OS_SysOpsWrite_b46584bc29297df9_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 0#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 7#4, 0#3), fun rt s el =>
    TLBI_VMALLE1_SysOpsWrite_d94c690b16646ffd_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 0#3 7#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 3#4, 0#3), fun rt s el =>
    TLBI_ALLE3IS_SysOpsWrite_f68dcd86f3998afd_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 0#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 7#4, 4#3), fun rt s el =>
    GCSPUSHX_SysOpsWrite_c023a281d843c45a_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 4#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 1#4, 4#3), fun rt s el =>
    TLBI_ALLE1OS_SysOpsWrite_a4cd3a06ce23d819_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 4#3 1#4 rt.toNat s el⟩,
  ⟨(1#3, 7#4, 2#4, 5#3), fun rt s el =>
    BRB_INJ_SysOpsWrite_9a0dba3ea5bd7523_el0 s.regs.PSTATE.EL 1#2 1#3 7#4 5#3 2#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 1#4, 0#3), fun rt s el =>
    IC_IALLUIS_SysOpsWrite_3eb8cc845c2f9444_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 0#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 7#4, 6#3), fun rt s el =>
    TLBI_VMALLS12E1_SysOpsWrite_04d7802e0a5bffbf_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 6#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 3#4, 6#3), fun rt s el =>
    TLBI_VMALLS12E1IS_SysOpsWrite_3dfe7b46e2ce9676_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 6#3 3#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 1#4, 4#3), fun rt s el =>
    TLBI_PAALLOS_SysOpsWrite_b02935bd045e4472_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 4#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 5#4, 0#3), fun rt s el =>
    IC_IALLU_SysOpsWrite_11cf556c15dd6d58_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 0#3 5#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 1#4, 0#3), fun rt s el =>
    TLBI_ALLE3OS_SysOpsWrite_7d60d9e9832a86fc_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 0#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 7#4, 8#4, 6#3), fun rt s el =>
    AT_S12E0R_SysOpsWrite_0c5b1bd4a1d08392_el0 s.regs.PSTATE.EL 1#2 4#3 7#4 6#3 8#4 rt.toNat s el⟩,
  ⟨(4#3, 7#4, 8#4, 7#3), fun rt s el =>
    AT_S12E0W_SysOpsWrite_ebaedef9bc851c96_el0 s.regs.PSTATE.EL 1#2 4#3 7#4 7#3 8#4 rt.toNat s el⟩,
  ⟨(4#3, 7#4, 8#4, 4#3), fun rt s el =>
    AT_S12E1R_SysOpsWrite_90c7bc3b4c4e8ad2_el0 s.regs.PSTATE.EL 1#2 4#3 7#4 4#3 8#4 rt.toNat s el⟩,
  ⟨(4#3, 7#4, 8#4, 5#3), fun rt s el =>
    AT_S12E1W_SysOpsWrite_1152e7884348cb33_el0 s.regs.PSTATE.EL 1#2 4#3 7#4 5#3 8#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 8#4, 2#3), fun rt s el =>
    AT_S1E0R_SysOpsWrite_40187a824e445931_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 2#3 8#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 9#4, 0#3), fun rt s el =>
    AT_S1E1RP_SysOpsWrite_597c8bbb547c9cc7_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 0#3 9#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 8#4, 0#3), fun rt s el =>
    AT_S1E1R_SysOpsWrite_efb944f010174dbe_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 0#3 8#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 9#4, 1#3), fun rt s el =>
    AT_S1E1WP_SysOpsWrite_56bf9c5f4fdf95fa_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 1#3 9#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 8#4, 1#3), fun rt s el =>
    AT_S1E1W_SysOpsWrite_97fd2fc3596f8e01_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 1#3 8#4 rt.toNat s el⟩,
  ⟨(4#3, 7#4, 8#4, 0#3), fun rt s el =>
    AT_S1E2R_SysOpsWrite_759b68e4499a5900_el0 s.regs.PSTATE.EL 1#2 4#3 7#4 0#3 8#4 rt.toNat s el⟩,
  ⟨(4#3, 7#4, 8#4, 1#3), fun rt s el =>
    AT_S1E2W_SysOpsWrite_f45a5d407163b4bd_el0 s.regs.PSTATE.EL 1#2 4#3 7#4 1#3 8#4 rt.toNat s el⟩,
  ⟨(6#3, 7#4, 8#4, 0#3), fun rt s el =>
    AT_S1E3R_SysOpsWrite_260837ba334806bd_el0 s.regs.PSTATE.EL 1#2 6#3 7#4 0#3 8#4 rt.toNat s el⟩
]

private def undefinedRows2 : List UndefinedRow := [
  ⟨(6#3, 7#4, 8#4, 1#3), fun rt s el =>
    AT_S1E3W_SysOpsWrite_6d38ab8c7cb15a2d_el0 s.regs.PSTATE.EL 1#2 6#3 7#4 1#3 8#4 rt.toNat s el⟩,
  ⟨(1#3, 7#4, 2#4, 4#3), fun rt s el =>
    BRB_IALL_SysOpsWrite_dd273770082db6a6_el0 s.regs.PSTATE.EL 1#2 1#3 7#4 4#3 2#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 10#4, 6#3), fun rt s el =>
    DC_CGDSW_SysOpsWrite_928589dc16baf135_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 6#3 10#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 10#4, 4#3), fun rt s el =>
    DC_CGSW_SysOpsWrite_1f93959761278ed4_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 4#3 10#4 rt.toNat s el⟩,
  ⟨(4#3, 7#4, 14#4, 7#3), fun rt s el =>
    DC_CIGDPAE_SysOpsWrite_8bfd8283adbf50a4_el0 s.regs.PSTATE.EL 1#2 4#3 7#4 7#3 14#4 rt.toNat s el⟩,
  ⟨(6#3, 7#4, 14#4, 5#3), fun rt s el =>
    DC_CIGDPAPA_SysOpsWrite_04c6858387bf2414_el0 s.regs.PSTATE.EL 1#2 6#3 7#4 5#3 14#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 14#4, 6#3), fun rt s el =>
    DC_CIGDSW_SysOpsWrite_b520ae0cd5c0ff01_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 6#3 14#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 14#4, 4#3), fun rt s el =>
    DC_CIGSW_SysOpsWrite_72fc6e114637ba18_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 4#3 14#4 rt.toNat s el⟩,
  ⟨(4#3, 7#4, 14#4, 0#3), fun rt s el =>
    DC_CIPAE_SysOpsWrite_ab72a0dcf6c65302_el0 s.regs.PSTATE.EL 1#2 4#3 7#4 0#3 14#4 rt.toNat s el⟩,
  ⟨(6#3, 7#4, 14#4, 1#3), fun rt s el =>
    DC_CIPAPA_SysOpsWrite_bec4067ecaf3ce6b_el0 s.regs.PSTATE.EL 1#2 6#3 7#4 1#3 14#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 10#4, 2#3), fun rt s el =>
    DC_CSW_SysOpsWrite_5e3c21c77aa230fd_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 2#3 10#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 6#4, 6#3), fun rt s el =>
    DC_IGDSW_SysOpsWrite_ad0a1d536c426f1f_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 6#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 6#4, 5#3), fun rt s el =>
    DC_IGDVAC_SysOpsWrite_2b2dc8b1efa4218a_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 5#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 6#4, 4#3), fun rt s el =>
    DC_IGSW_SysOpsWrite_b40e0b982eab4603_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 4#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 6#4, 3#3), fun rt s el =>
    DC_IGVAC_SysOpsWrite_79e5a655957681f5_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 3#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 6#4, 2#3), fun rt s el =>
    DC_ISW_SysOpsWrite_d415f7441de61c87_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 2#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 7#4, 6#4, 1#3), fun rt s el =>
    DC_IVAC_SysOpsWrite_9a59a62370daa1c9_el0 s.regs.PSTATE.EL 1#2 0#3 7#4 1#3 6#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 3#4, 4#3), fun rt s el =>
    TLBI_ALLE1IS_SysOpsWrite_03d7588893774850_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 4#3 3#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 1#4, 4#3), fun rt s el =>
    TLBI_ALLE1OS_SysOpsWrite_614f5311238ca5e2_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 4#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 7#4, 4#3), fun rt s el =>
    TLBI_ALLE1_SysOpsWrite_23dd50d9423d8d4d_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 4#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 3#4, 0#3), fun rt s el =>
    TLBI_ALLE2IS_SysOpsWrite_710719471e64d3ba_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 0#3 3#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 3#4, 0#3), fun rt s el =>
    TLBI_ALLE2IS_SysOpsWrite_8a96112ff6953240_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 0#3 3#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 1#4, 0#3), fun rt s el =>
    TLBI_ALLE2OS_SysOpsWrite_1134fdc29a86072a_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 0#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 7#4, 0#3), fun rt s el =>
    TLBI_ALLE2_SysOpsWrite_6a07d2a37a89d31f_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 0#3 7#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 3#4, 0#3), fun rt s el =>
    TLBI_ALLE3IS_SysOpsWrite_95e13b1ef487429e_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 0#3 3#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 1#4, 0#3), fun rt s el =>
    TLBI_ALLE3OS_SysOpsWrite_f5180bd2c6904111_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 0#3 1#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 7#4, 0#3), fun rt s el =>
    TLBI_ALLE3_SysOpsWrite_154b769b60a9a83a_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 0#3 7#4 rt.toNat s el⟩
]

private def undefinedRows3 : List UndefinedRow := [
  ⟨(6#3, 8#4, 7#4, 0#3), fun rt s el =>
    TLBI_ALLE3_SysOpsWrite_f67a5db4b11c6ca5_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 0#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 3#4, 2#3), fun rt s el =>
    TLBI_ASIDE1IS_SysOpsWrite_15d557e1f93ce504_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 2#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 3#4, 2#3), fun rt s el =>
    TLBI_ASIDE1IS_SysOpsWrite_3a685bcc71f41a1f_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 2#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 1#4, 2#3), fun rt s el =>
    TLBI_ASIDE1OS_SysOpsWrite_5c902fb0e3a0ba5e_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 2#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 1#4, 2#3), fun rt s el =>
    TLBI_ASIDE1OS_SysOpsWrite_c650faaab3ae9387_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 2#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 7#4, 2#3), fun rt s el =>
    TLBI_ASIDE1_SysOpsWrite_06d13305aa0971fa_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 2#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 7#4, 2#3), fun rt s el =>
    TLBI_ASIDE1_SysOpsWrite_43318f45323f6d95_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 2#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 0#4, 1#3), fun rt s el =>
    TLBI_IPAS2E1IS_SysOpsWrite_4c58dae59e564c5f_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 1#3 0#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 0#4, 1#3), fun rt s el =>
    TLBI_IPAS2E1IS_SysOpsWrite_ccc65f430a044914_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 1#3 0#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 4#4, 0#3), fun rt s el =>
    TLBI_IPAS2E1OS_SysOpsWrite_309d90a600b530a7_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 0#3 4#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 4#4, 0#3), fun rt s el =>
    TLBI_IPAS2E1OS_SysOpsWrite_39b2c10069047b39_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 0#3 4#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 4#4, 1#3), fun rt s el =>
    TLBI_IPAS2E1_SysOpsWrite_97895c8e9b4d80f7_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 1#3 4#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 4#4, 1#3), fun rt s el =>
    TLBI_IPAS2E1_SysOpsWrite_b3136916ac77cb10_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 1#3 4#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 0#4, 5#3), fun rt s el =>
    TLBI_IPAS2LE1IS_SysOpsWrite_48fbca66415d71e4_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 5#3 0#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 0#4, 5#3), fun rt s el =>
    TLBI_IPAS2LE1IS_SysOpsWrite_9d56cb10a3da298e_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 5#3 0#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 4#4, 4#3), fun rt s el =>
    TLBI_IPAS2LE1OS_SysOpsWrite_f065e8faf0d6b28c_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 4#3 4#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 4#4, 5#3), fun rt s el =>
    TLBI_IPAS2LE1_SysOpsWrite_78a7997e8d77efab_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 5#3 4#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 4#4, 5#3), fun rt s el =>
    TLBI_IPAS2LE1_SysOpsWrite_cf8d18b6c0e5014a_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 5#3 4#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 7#4, 4#3), fun rt s el =>
    TLBI_PAALL_SysOpsWrite_30c81768c02bd90b_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 4#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 0#4, 2#3), fun rt s el =>
    TLBI_RIPAS2E1IS_SysOpsWrite_7f8b016dbe13814c_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 2#3 0#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 0#4, 2#3), fun rt s el =>
    TLBI_RIPAS2E1IS_SysOpsWrite_f517d8205e0bc7df_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 2#3 0#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 4#4, 3#3), fun rt s el =>
    TLBI_RIPAS2E1OS_SysOpsWrite_2c91dee891ab3686_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 3#3 4#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 4#4, 2#3), fun rt s el =>
    TLBI_RIPAS2E1_SysOpsWrite_49a01b03635148d3_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 2#3 4#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 0#4, 6#3), fun rt s el =>
    TLBI_RIPAS2LE1IS_SysOpsWrite_34cdbedbc256d566_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 6#3 0#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 0#4, 6#3), fun rt s el =>
    TLBI_RIPAS2LE1IS_SysOpsWrite_73eb52c0eda77b8c_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 6#3 0#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 4#4, 7#3), fun rt s el =>
    TLBI_RIPAS2LE1OS_SysOpsWrite_54085ab636364748_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 7#3 4#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 4#4, 7#3), fun rt s el =>
    TLBI_RIPAS2LE1OS_SysOpsWrite_d4ca3cdc19ea21bb_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 7#3 4#4 rt.toNat s el⟩
]

private def undefinedRows4 : List UndefinedRow := [
  ⟨(4#3, 9#4, 4#4, 6#3), fun rt s el =>
    TLBI_RIPAS2LE1_SysOpsWrite_360bee3e5adad3b9_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 6#3 4#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 4#4, 7#3), fun rt s el =>
    TLBI_RPALOS_SysOpsWrite_a11d11817d32a6eb_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 7#3 4#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 4#4, 3#3), fun rt s el =>
    TLBI_RPAOS_SysOpsWrite_a15697b49d6ed58f_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 3#3 4#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 2#4, 3#3), fun rt s el =>
    TLBI_RVAAE1IS_SysOpsWrite_18faceee87b47845_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 3#3 2#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 5#4, 3#3), fun rt s el =>
    TLBI_RVAAE1OS_SysOpsWrite_b1f4b958ef6b7447_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 3#3 5#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 5#4, 3#3), fun rt s el =>
    TLBI_RVAAE1OS_SysOpsWrite_c9ef60d478317354_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 3#3 5#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 6#4, 3#3), fun rt s el =>
    TLBI_RVAAE1_SysOpsWrite_801459dbccf15998_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 3#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 6#4, 3#3), fun rt s el =>
    TLBI_RVAAE1_SysOpsWrite_acd078309ca68103_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 3#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 2#4, 7#3), fun rt s el =>
    TLBI_RVAALE1IS_SysOpsWrite_32a7dfc802182d9a_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 7#3 2#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 2#4, 7#3), fun rt s el =>
    TLBI_RVAALE1IS_SysOpsWrite_5a66384446cc9c01_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 7#3 2#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 5#4, 7#3), fun rt s el =>
    TLBI_RVAALE1OS_SysOpsWrite_a50e7acf9414f0e5_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 7#3 5#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 6#4, 7#3), fun rt s el =>
    TLBI_RVAALE1_SysOpsWrite_2add4c21d48f4ea4_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 7#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 2#4, 1#3), fun rt s el =>
    TLBI_RVAE1IS_SysOpsWrite_2b703b96d2b79219_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 1#3 2#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 2#4, 1#3), fun rt s el =>
    TLBI_RVAE1IS_SysOpsWrite_2c882bcfeb863fe7_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 1#3 2#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 5#4, 1#3), fun rt s el =>
    TLBI_RVAE1OS_SysOpsWrite_46e21ce75556305b_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 1#3 5#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 5#4, 1#3), fun rt s el =>
    TLBI_RVAE1OS_SysOpsWrite_f77553e58265d00e_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 1#3 5#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 6#4, 1#3), fun rt s el =>
    TLBI_RVAE1_SysOpsWrite_ab1d44d851006a7d_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 1#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 6#4, 1#3), fun rt s el =>
    TLBI_RVAE1_SysOpsWrite_df0eae7799136807_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 1#3 6#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 2#4, 1#3), fun rt s el =>
    TLBI_RVAE2IS_SysOpsWrite_16afb405c0e2ea02_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 1#3 2#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 2#4, 1#3), fun rt s el =>
    TLBI_RVAE2IS_SysOpsWrite_f9126da69ce69c19_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 1#3 2#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 5#4, 1#3), fun rt s el =>
    TLBI_RVAE2OS_SysOpsWrite_0ebf53e3aa0f8f7f_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 1#3 5#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 5#4, 1#3), fun rt s el =>
    TLBI_RVAE2OS_SysOpsWrite_46b110246aedd461_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 1#3 5#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 6#4, 1#3), fun rt s el =>
    TLBI_RVAE2_SysOpsWrite_ae783e9b4ab84ab2_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 1#3 6#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 6#4, 1#3), fun rt s el =>
    TLBI_RVAE2_SysOpsWrite_b0982ca76d6c7651_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 1#3 6#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 2#4, 1#3), fun rt s el =>
    TLBI_RVAE3IS_SysOpsWrite_61186878beebdd00_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 1#3 2#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 5#4, 1#3), fun rt s el =>
    TLBI_RVAE3OS_SysOpsWrite_b68e938dbaed6553_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 1#3 5#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 6#4, 1#3), fun rt s el =>
    TLBI_RVAE3_SysOpsWrite_9115183869722fc4_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 1#3 6#4 rt.toNat s el⟩
]

private def undefinedRows5 : List UndefinedRow := [
  ⟨(6#3, 9#4, 6#4, 1#3), fun rt s el =>
    TLBI_RVAE3_SysOpsWrite_aa377993d94b4c2a_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 1#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 2#4, 5#3), fun rt s el =>
    TLBI_RVALE1IS_SysOpsWrite_9c213afe5c766789_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 5#3 2#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 5#4, 5#3), fun rt s el =>
    TLBI_RVALE1OS_SysOpsWrite_45c25f2a662eaa2a_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 5#3 5#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 5#4, 5#3), fun rt s el =>
    TLBI_RVALE1OS_SysOpsWrite_4e52e85810812d01_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 5#3 5#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 6#4, 5#3), fun rt s el =>
    TLBI_RVALE1_SysOpsWrite_21535728b556e5b1_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 5#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 6#4, 5#3), fun rt s el =>
    TLBI_RVALE1_SysOpsWrite_cc74fa175b762bc3_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 5#3 6#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 2#4, 5#3), fun rt s el =>
    TLBI_RVALE2IS_SysOpsWrite_c832bf01bcbc2cc0_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 5#3 2#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 2#4, 5#3), fun rt s el =>
    TLBI_RVALE2IS_SysOpsWrite_ca640565cc2dea92_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 5#3 2#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 5#4, 5#3), fun rt s el =>
    TLBI_RVALE2OS_SysOpsWrite_0b11b74e4b3a3cfe_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 5#3 5#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 5#4, 5#3), fun rt s el =>
    TLBI_RVALE2OS_SysOpsWrite_36a17e51dcbb19d2_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 5#3 5#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 6#4, 5#3), fun rt s el =>
    TLBI_RVALE2_SysOpsWrite_a051bc1bccde7cd9_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 5#3 6#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 6#4, 5#3), fun rt s el =>
    TLBI_RVALE2_SysOpsWrite_be8d66432234a830_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 5#3 6#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 2#4, 5#3), fun rt s el =>
    TLBI_RVALE3IS_SysOpsWrite_7257c0dcb24e4a80_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 5#3 2#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 2#4, 5#3), fun rt s el =>
    TLBI_RVALE3IS_SysOpsWrite_879fb376d7b6807d_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 5#3 2#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 5#4, 5#3), fun rt s el =>
    TLBI_RVALE3OS_SysOpsWrite_ac643f4910daad7d_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 5#3 5#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 5#4, 5#3), fun rt s el =>
    TLBI_RVALE3OS_SysOpsWrite_bdb9e7fcdda16e82_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 5#3 5#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 6#4, 5#3), fun rt s el =>
    TLBI_RVALE3_SysOpsWrite_c0f76daa7c4a5790_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 5#3 6#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 3#4, 3#3), fun rt s el =>
    TLBI_VAAE1IS_SysOpsWrite_b0e95e7b2139780d_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 3#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 3#4, 3#3), fun rt s el =>
    TLBI_VAAE1IS_SysOpsWrite_c037245209e28a04_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 3#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 1#4, 3#3), fun rt s el =>
    TLBI_VAAE1OS_SysOpsWrite_c65f7d2b6a47a2f3_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 3#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 1#4, 3#3), fun rt s el =>
    TLBI_VAAE1OS_SysOpsWrite_e3dbcbfec1559aff_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 3#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 7#4, 3#3), fun rt s el =>
    TLBI_VAAE1_SysOpsWrite_155f359039903b2f_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 3#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 1#4, 7#3), fun rt s el =>
    TLBI_VAALE1OS_SysOpsWrite_0f5703d12bddab98_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 7#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 7#4, 7#3), fun rt s el =>
    TLBI_VAALE1_SysOpsWrite_51c1b09ad1bac112_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 7#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 7#4, 7#3), fun rt s el =>
    TLBI_VAALE1_SysOpsWrite_a96cfc69a6f87bef_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 7#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 3#4, 1#3), fun rt s el =>
    TLBI_VAE1IS_SysOpsWrite_4976b291164ac150_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 1#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 3#4, 1#3), fun rt s el =>
    TLBI_VAE1IS_SysOpsWrite_c27f5fb50c845520_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 1#3 3#4 rt.toNat s el⟩
]

private def undefinedRows6 : List UndefinedRow := [
  ⟨(0#3, 9#4, 1#4, 1#3), fun rt s el =>
    TLBI_VAE1OS_SysOpsWrite_7d3a74604ad2dbdf_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 1#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 1#4, 1#3), fun rt s el =>
    TLBI_VAE1OS_SysOpsWrite_8c67238bf7f814e9_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 1#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 7#4, 1#3), fun rt s el =>
    TLBI_VAE1_SysOpsWrite_30eaded0ddf7ab9d_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 1#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 7#4, 1#3), fun rt s el =>
    TLBI_VAE1_SysOpsWrite_cdcaa8b8b8d87463_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 1#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 3#4, 1#3), fun rt s el =>
    TLBI_VAE2IS_SysOpsWrite_b944414311b6f47e_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 1#3 3#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 3#4, 1#3), fun rt s el =>
    TLBI_VAE2IS_SysOpsWrite_ba6a5005f8e50b0a_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 1#3 3#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 1#4, 1#3), fun rt s el =>
    TLBI_VAE2OS_SysOpsWrite_6f840e706adb25b2_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 1#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 1#4, 1#3), fun rt s el =>
    TLBI_VAE2OS_SysOpsWrite_f8b097ac65738708_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 1#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 7#4, 1#3), fun rt s el =>
    TLBI_VAE2_SysOpsWrite_ab883e6d7c8e2e48_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 1#3 7#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 3#4, 1#3), fun rt s el =>
    TLBI_VAE3IS_SysOpsWrite_067b7469c1e1bb6d_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 1#3 3#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 3#4, 1#3), fun rt s el =>
    TLBI_VAE3IS_SysOpsWrite_26beb941bc870811_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 1#3 3#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 1#4, 1#3), fun rt s el =>
    TLBI_VAE3OS_SysOpsWrite_1c55c5510bb06701_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 1#3 1#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 7#4, 1#3), fun rt s el =>
    TLBI_VAE3_SysOpsWrite_41a4620adcceb248_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 1#3 7#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 7#4, 1#3), fun rt s el =>
    TLBI_VAE3_SysOpsWrite_de8987d56f578140_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 1#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 3#4, 5#3), fun rt s el =>
    TLBI_VALE1IS_SysOpsWrite_0978356bc7a2174b_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 5#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 3#4, 5#3), fun rt s el =>
    TLBI_VALE1IS_SysOpsWrite_9c420b123e788777_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 5#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 1#4, 5#3), fun rt s el =>
    TLBI_VALE1OS_SysOpsWrite_98a393eb5d247245_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 5#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 1#4, 5#3), fun rt s el =>
    TLBI_VALE1OS_SysOpsWrite_ea84e7b4286ea314_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 5#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 7#4, 5#3), fun rt s el =>
    TLBI_VALE1_SysOpsWrite_21ea80b02f894ffa_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 5#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 3#4, 5#3), fun rt s el =>
    TLBI_VALE2IS_SysOpsWrite_854ef2fc0be4152d_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 5#3 3#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 1#4, 5#3), fun rt s el =>
    TLBI_VALE2OS_SysOpsWrite_9fccdf3bc89cf2de_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 5#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 7#4, 5#3), fun rt s el =>
    TLBI_VALE2_SysOpsWrite_2a4e0248c72159b4_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 5#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 8#4, 7#4, 5#3), fun rt s el =>
    TLBI_VALE2_SysOpsWrite_2fb1c62ae3ec4f94_el0 s.regs.PSTATE.EL 1#2 4#3 8#4 5#3 7#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 3#4, 5#3), fun rt s el =>
    TLBI_VALE3IS_SysOpsWrite_4c94c8515b6e4dd8_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 5#3 3#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 3#4, 5#3), fun rt s el =>
    TLBI_VALE3IS_SysOpsWrite_dae432255a8b0524_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 5#3 3#4 rt.toNat s el⟩,
  ⟨(6#3, 9#4, 1#4, 5#3), fun rt s el =>
    TLBI_VALE3OS_SysOpsWrite_767bde9c297cce04_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 5#3 1#4 rt.toNat s el⟩,
  ⟨(6#3, 8#4, 7#4, 5#3), fun rt s el =>
    TLBI_VALE3_SysOpsWrite_6432751b5694bad8_el0 s.regs.PSTATE.EL 1#2 6#3 8#4 5#3 7#4 rt.toNat s el⟩
]

private def undefinedRows7 : List UndefinedRow := [
  ⟨(6#3, 9#4, 7#4, 5#3), fun rt s el =>
    TLBI_VALE3_SysOpsWrite_eb6afd5e3f195389_el0 s.regs.PSTATE.EL 1#2 6#3 9#4 5#3 7#4 rt.toNat s el⟩,
  ⟨(0#3, 8#4, 3#4, 0#3), fun rt s el =>
    TLBI_VMALLE1IS_SysOpsWrite_8653d883f8306258_el0 s.regs.PSTATE.EL 1#2 0#3 8#4 0#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 3#4, 0#3), fun rt s el =>
    TLBI_VMALLE1IS_SysOpsWrite_b92e6f7b045bcd26_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 0#3 3#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 1#4, 0#3), fun rt s el =>
    TLBI_VMALLE1OS_SysOpsWrite_9b7b764d81828e24_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 0#3 1#4 rt.toNat s el⟩,
  ⟨(0#3, 9#4, 7#4, 0#3), fun rt s el =>
    TLBI_VMALLE1_SysOpsWrite_bcd60b78fb7e2b4a_el0 s.regs.PSTATE.EL 1#2 0#3 9#4 0#3 7#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 3#4, 6#3), fun rt s el =>
    TLBI_VMALLS12E1IS_SysOpsWrite_94de5730f49bdd76_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 6#3 3#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 1#4, 6#3), fun rt s el =>
    TLBI_VMALLS12E1OS_SysOpsWrite_98d1faaee38ba3a7_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 6#3 1#4 rt.toNat s el⟩,
  ⟨(4#3, 9#4, 7#4, 6#3), fun rt s el =>
    TLBI_VMALLS12E1_SysOpsWrite_252a42c486a42c51_el0 s.regs.PSTATE.EL 1#2 4#3 9#4 6#3 7#4 rt.toNat s el⟩
]

private def undefinedRows := undefinedRows0 ++ undefinedRows1 ++ undefinedRows2 ++ undefinedRows3 ++ undefinedRows4 ++ undefinedRows5 ++ undefinedRows6 ++ undefinedRows7

/-- Allocated SYS encodings whose selected source handlers immediately raise Undefined at EL0. -/
def sysEl0UndefinedKeys : List (BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3) :=
  undefinedRows.map (·.key)

theorem sysEl0UndefinedKeys_nodup : sysEl0UndefinedKeys.Nodup := by decide

theorem sysExecute_undefined_of_key (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysEl0UndefinedKeys) (el : s.regs.PSTATE.EL = 0#2) :
    Sys.execute x s = .error (.User (.Error_Undefined ())) s := by
  obtain ⟨row, _, keyed⟩ := List.mem_map.mp selected
  have actual := row.reject x.rt s el
  rw [keyed] at actual
  exact actual

end IsaWitness.Std.UserView.Decode
end
