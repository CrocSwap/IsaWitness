/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWBase
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Arch.Exception.Internal.Run

/-! # SYS dispatch, part a: operations that raise `Error_Undefined` at EL0

Each `opsW.<op>` is `Ps W sX` of one `AArch64_AutoGen_SysOpsWrite` branch whose EL0 path, after its register
reads and feature queries, raises `Error_Undefined` at the unchanged state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem opsW.AT_S12E0R_SysOpsWrite_0c5b1bd4a1d08392 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S12E0R_SysOpsWrite_0c5b1bd4a1d08392 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S12E0R_SysOpsWrite_0c5b1bd4a1d08392
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S12E0W_SysOpsWrite_ebaedef9bc851c96 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S12E0W_SysOpsWrite_ebaedef9bc851c96 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S12E0W_SysOpsWrite_ebaedef9bc851c96
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S12E1R_SysOpsWrite_90c7bc3b4c4e8ad2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S12E1R_SysOpsWrite_90c7bc3b4c4e8ad2 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S12E1R_SysOpsWrite_90c7bc3b4c4e8ad2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S12E1W_SysOpsWrite_1152e7884348cb33 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S12E1W_SysOpsWrite_1152e7884348cb33 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S12E1W_SysOpsWrite_1152e7884348cb33
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E0R_SysOpsWrite_40187a824e445931 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E0R_SysOpsWrite_40187a824e445931 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E0R_SysOpsWrite_40187a824e445931
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E0W_SysOpsWrite_5d5981498f3ff63f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E0W_SysOpsWrite_5d5981498f3ff63f el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E0W_SysOpsWrite_5d5981498f3ff63f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E1RP_SysOpsWrite_597c8bbb547c9cc7 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E1RP_SysOpsWrite_597c8bbb547c9cc7 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E1RP_SysOpsWrite_597c8bbb547c9cc7
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E1R_SysOpsWrite_efb944f010174dbe (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E1R_SysOpsWrite_efb944f010174dbe el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E1R_SysOpsWrite_efb944f010174dbe
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E1WP_SysOpsWrite_56bf9c5f4fdf95fa (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E1WP_SysOpsWrite_56bf9c5f4fdf95fa el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E1WP_SysOpsWrite_56bf9c5f4fdf95fa
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E1W_SysOpsWrite_97fd2fc3596f8e01 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E1W_SysOpsWrite_97fd2fc3596f8e01 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E1W_SysOpsWrite_97fd2fc3596f8e01
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E2R_SysOpsWrite_759b68e4499a5900 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E2R_SysOpsWrite_759b68e4499a5900 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E2R_SysOpsWrite_759b68e4499a5900
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E2W_SysOpsWrite_f45a5d407163b4bd (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E2W_SysOpsWrite_f45a5d407163b4bd el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E2W_SysOpsWrite_f45a5d407163b4bd
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E3R_SysOpsWrite_260837ba334806bd (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E3R_SysOpsWrite_260837ba334806bd el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E3R_SysOpsWrite_260837ba334806bd
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.AT_S1E3W_SysOpsWrite_6d38ab8c7cb15a2d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.AT_S1E3W_SysOpsWrite_6d38ab8c7cb15a2d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.AT_S1E3W_SysOpsWrite_6d38ab8c7cb15a2d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.BRB_IALL_SysOpsWrite_dd273770082db6a6 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.BRB_IALL_SysOpsWrite_dd273770082db6a6 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.BRB_IALL_SysOpsWrite_dd273770082db6a6
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.BRB_INJ_SysOpsWrite_9a0dba3ea5bd7523 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.BRB_INJ_SysOpsWrite_9a0dba3ea5bd7523 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.BRB_INJ_SysOpsWrite_9a0dba3ea5bd7523
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CGDSW_SysOpsWrite_928589dc16baf135 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CGDSW_SysOpsWrite_928589dc16baf135 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CGDSW_SysOpsWrite_928589dc16baf135
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CGSW_SysOpsWrite_1f93959761278ed4 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CGSW_SysOpsWrite_1f93959761278ed4 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CGSW_SysOpsWrite_1f93959761278ed4
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CIGDPAE_SysOpsWrite_8bfd8283adbf50a4 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CIGDPAE_SysOpsWrite_8bfd8283adbf50a4 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CIGDPAE_SysOpsWrite_8bfd8283adbf50a4
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CIGDPAPA_SysOpsWrite_04c6858387bf2414 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CIGDPAPA_SysOpsWrite_04c6858387bf2414 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CIGDPAPA_SysOpsWrite_04c6858387bf2414
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CIGDSW_SysOpsWrite_b520ae0cd5c0ff01 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CIGDSW_SysOpsWrite_b520ae0cd5c0ff01 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CIGDSW_SysOpsWrite_b520ae0cd5c0ff01
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CIGSW_SysOpsWrite_72fc6e114637ba18 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CIGSW_SysOpsWrite_72fc6e114637ba18 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CIGSW_SysOpsWrite_72fc6e114637ba18
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CIPAE_SysOpsWrite_ab72a0dcf6c65302 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CIPAE_SysOpsWrite_ab72a0dcf6c65302 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CIPAE_SysOpsWrite_ab72a0dcf6c65302
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CIPAPA_SysOpsWrite_bec4067ecaf3ce6b (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CIPAPA_SysOpsWrite_bec4067ecaf3ce6b el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CIPAPA_SysOpsWrite_bec4067ecaf3ce6b
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CISW_SysOpsWrite_b065e0cdcdd8276d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CISW_SysOpsWrite_b065e0cdcdd8276d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CISW_SysOpsWrite_b065e0cdcdd8276d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_CSW_SysOpsWrite_5e3c21c77aa230fd (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_CSW_SysOpsWrite_5e3c21c77aa230fd el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_CSW_SysOpsWrite_5e3c21c77aa230fd
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_IGDSW_SysOpsWrite_ad0a1d536c426f1f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_IGDSW_SysOpsWrite_ad0a1d536c426f1f el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_IGDSW_SysOpsWrite_ad0a1d536c426f1f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_IGDVAC_SysOpsWrite_2b2dc8b1efa4218a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_IGDVAC_SysOpsWrite_2b2dc8b1efa4218a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_IGDVAC_SysOpsWrite_2b2dc8b1efa4218a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_IGSW_SysOpsWrite_b40e0b982eab4603 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_IGSW_SysOpsWrite_b40e0b982eab4603 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_IGSW_SysOpsWrite_b40e0b982eab4603
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_IGVAC_SysOpsWrite_79e5a655957681f5 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_IGVAC_SysOpsWrite_79e5a655957681f5 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_IGVAC_SysOpsWrite_79e5a655957681f5
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_ISW_SysOpsWrite_d415f7441de61c87 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_ISW_SysOpsWrite_d415f7441de61c87 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_ISW_SysOpsWrite_d415f7441de61c87
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.DC_IVAC_SysOpsWrite_9a59a62370daa1c9 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.DC_IVAC_SysOpsWrite_9a59a62370daa1c9 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.DC_IVAC_SysOpsWrite_9a59a62370daa1c9
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.GCSPOPCX_SysOpsWrite_8b33b35a7177cc05 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.GCSPOPCX_SysOpsWrite_8b33b35a7177cc05 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.GCSPOPCX_SysOpsWrite_8b33b35a7177cc05
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.GCSPOPX_SysOpsWrite_f5624b6324bc7c49 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.GCSPOPX_SysOpsWrite_f5624b6324bc7c49 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.GCSPOPX_SysOpsWrite_f5624b6324bc7c49
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.GCSPUSHX_SysOpsWrite_c023a281d843c45a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.GCSPUSHX_SysOpsWrite_c023a281d843c45a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.GCSPUSHX_SysOpsWrite_c023a281d843c45a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.IC_IALLUIS_SysOpsWrite_3eb8cc845c2f9444 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.IC_IALLUIS_SysOpsWrite_3eb8cc845c2f9444 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.IC_IALLUIS_SysOpsWrite_3eb8cc845c2f9444
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.IC_IALLU_SysOpsWrite_11cf556c15dd6d58 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.IC_IALLU_SysOpsWrite_11cf556c15dd6d58 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.IC_IALLU_SysOpsWrite_11cf556c15dd6d58
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE1IS_SysOpsWrite_03d7588893774850 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE1IS_SysOpsWrite_03d7588893774850 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE1IS_SysOpsWrite_03d7588893774850
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE1IS_SysOpsWrite_549e403ce92161b6 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE1IS_SysOpsWrite_549e403ce92161b6 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE1IS_SysOpsWrite_549e403ce92161b6
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE1OS_SysOpsWrite_614f5311238ca5e2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE1OS_SysOpsWrite_614f5311238ca5e2 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE1OS_SysOpsWrite_614f5311238ca5e2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE1OS_SysOpsWrite_a4cd3a06ce23d819 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE1OS_SysOpsWrite_a4cd3a06ce23d819 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE1OS_SysOpsWrite_a4cd3a06ce23d819
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE1_SysOpsWrite_23dd50d9423d8d4d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE1_SysOpsWrite_23dd50d9423d8d4d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE1_SysOpsWrite_23dd50d9423d8d4d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE1_SysOpsWrite_b217b426d8c641ae (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE1_SysOpsWrite_b217b426d8c641ae el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE1_SysOpsWrite_b217b426d8c641ae
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE2IS_SysOpsWrite_710719471e64d3ba (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE2IS_SysOpsWrite_710719471e64d3ba el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE2IS_SysOpsWrite_710719471e64d3ba
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE2IS_SysOpsWrite_8a96112ff6953240 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE2IS_SysOpsWrite_8a96112ff6953240 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE2IS_SysOpsWrite_8a96112ff6953240
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE2OS_SysOpsWrite_1134fdc29a86072a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE2OS_SysOpsWrite_1134fdc29a86072a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE2OS_SysOpsWrite_1134fdc29a86072a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE2OS_SysOpsWrite_b46584bc29297df9 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE2OS_SysOpsWrite_b46584bc29297df9 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE2OS_SysOpsWrite_b46584bc29297df9
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE2_SysOpsWrite_6a07d2a37a89d31f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE2_SysOpsWrite_6a07d2a37a89d31f el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE2_SysOpsWrite_6a07d2a37a89d31f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE2_SysOpsWrite_e9f6ac4ef52598b3 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE2_SysOpsWrite_e9f6ac4ef52598b3 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE2_SysOpsWrite_e9f6ac4ef52598b3
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE3IS_SysOpsWrite_95e13b1ef487429e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE3IS_SysOpsWrite_95e13b1ef487429e el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE3IS_SysOpsWrite_95e13b1ef487429e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

