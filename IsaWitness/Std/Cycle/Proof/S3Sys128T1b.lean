/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWBase
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Arch.Exception.Internal.Run

/-! # 128-bit system dispatch, part b: operations that raise `Error_Undefined` at EL0 -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem op128.TLBIP_RVAE1_SysOpsWrite128_f48006a3d9b88992 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE1_SysOpsWrite128_f48006a3d9b88992 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE1_SysOpsWrite128_f48006a3d9b88992
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE2IS_SysOpsWrite128_2948c6fb18c42d37 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE2IS_SysOpsWrite128_2948c6fb18c42d37 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE2IS_SysOpsWrite128_2948c6fb18c42d37
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE2IS_SysOpsWrite128_37a80b444583dcfc (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE2IS_SysOpsWrite128_37a80b444583dcfc el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE2IS_SysOpsWrite128_37a80b444583dcfc
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE2OS_SysOpsWrite128_056a89fd4c4c08d4 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE2OS_SysOpsWrite128_056a89fd4c4c08d4 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE2OS_SysOpsWrite128_056a89fd4c4c08d4
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE2OS_SysOpsWrite128_e6b87760c99e44b3 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE2OS_SysOpsWrite128_e6b87760c99e44b3 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE2OS_SysOpsWrite128_e6b87760c99e44b3
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE2_SysOpsWrite128_86fa76bdb392deaa (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE2_SysOpsWrite128_86fa76bdb392deaa el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE2_SysOpsWrite128_86fa76bdb392deaa
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE2_SysOpsWrite128_b5df47d526785ddb (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE2_SysOpsWrite128_b5df47d526785ddb el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE2_SysOpsWrite128_b5df47d526785ddb
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE3IS_SysOpsWrite128_46b2dc8d96c6ca59 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE3IS_SysOpsWrite128_46b2dc8d96c6ca59 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE3IS_SysOpsWrite128_46b2dc8d96c6ca59
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE3IS_SysOpsWrite128_b118fa02f013962a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE3IS_SysOpsWrite128_b118fa02f013962a el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE3IS_SysOpsWrite128_b118fa02f013962a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE3OS_SysOpsWrite128_2d1acd5b6076c150 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE3OS_SysOpsWrite128_2d1acd5b6076c150 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE3OS_SysOpsWrite128_2d1acd5b6076c150
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE3OS_SysOpsWrite128_33932d5a554256a9 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE3OS_SysOpsWrite128_33932d5a554256a9 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE3OS_SysOpsWrite128_33932d5a554256a9
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE3_SysOpsWrite128_66b8dabb6e1234b5 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE3_SysOpsWrite128_66b8dabb6e1234b5 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE3_SysOpsWrite128_66b8dabb6e1234b5
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE3_SysOpsWrite128_c37498e172f8a592 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE3_SysOpsWrite128_c37498e172f8a592 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE3_SysOpsWrite128_c37498e172f8a592
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE1IS_SysOpsWrite128_224b4e2dae034d4f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE1IS_SysOpsWrite128_224b4e2dae034d4f el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE1IS_SysOpsWrite128_224b4e2dae034d4f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE1IS_SysOpsWrite128_cf2c532882ecc547 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE1IS_SysOpsWrite128_cf2c532882ecc547 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE1IS_SysOpsWrite128_cf2c532882ecc547
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE1OS_SysOpsWrite128_1b08f32f781f6c38 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE1OS_SysOpsWrite128_1b08f32f781f6c38 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE1OS_SysOpsWrite128_1b08f32f781f6c38
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE1OS_SysOpsWrite128_61edb4ff984a675a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE1OS_SysOpsWrite128_61edb4ff984a675a el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE1OS_SysOpsWrite128_61edb4ff984a675a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE1_SysOpsWrite128_1ab99e0606965efe (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE1_SysOpsWrite128_1ab99e0606965efe el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE1_SysOpsWrite128_1ab99e0606965efe
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE1_SysOpsWrite128_a58a625d30647a57 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE1_SysOpsWrite128_a58a625d30647a57 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE1_SysOpsWrite128_a58a625d30647a57
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE2IS_SysOpsWrite128_6ce0d3b37f2eb132 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE2IS_SysOpsWrite128_6ce0d3b37f2eb132 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE2IS_SysOpsWrite128_6ce0d3b37f2eb132
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE2IS_SysOpsWrite128_f13b8d96621db228 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE2IS_SysOpsWrite128_f13b8d96621db228 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE2IS_SysOpsWrite128_f13b8d96621db228
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE2OS_SysOpsWrite128_4cbf07be986045b1 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE2OS_SysOpsWrite128_4cbf07be986045b1 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE2OS_SysOpsWrite128_4cbf07be986045b1
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE2OS_SysOpsWrite128_cdc44a4c2d2759bb (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE2OS_SysOpsWrite128_cdc44a4c2d2759bb el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE2OS_SysOpsWrite128_cdc44a4c2d2759bb
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE2_SysOpsWrite128_58a5be41d9a1fad2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE2_SysOpsWrite128_58a5be41d9a1fad2 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE2_SysOpsWrite128_58a5be41d9a1fad2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE2_SysOpsWrite128_aba1731a5a045759 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE2_SysOpsWrite128_aba1731a5a045759 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE2_SysOpsWrite128_aba1731a5a045759
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE3IS_SysOpsWrite128_2e388db98e6348e6 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE3IS_SysOpsWrite128_2e388db98e6348e6 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE3IS_SysOpsWrite128_2e388db98e6348e6
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE3IS_SysOpsWrite128_46d9aa7cf0e1fea9 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE3IS_SysOpsWrite128_46d9aa7cf0e1fea9 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE3IS_SysOpsWrite128_46d9aa7cf0e1fea9
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE3OS_SysOpsWrite128_4554dd46823f3440 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE3OS_SysOpsWrite128_4554dd46823f3440 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE3OS_SysOpsWrite128_4554dd46823f3440
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE3OS_SysOpsWrite128_49511edcb37be47c (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE3OS_SysOpsWrite128_49511edcb37be47c el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE3OS_SysOpsWrite128_49511edcb37be47c
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE3_SysOpsWrite128_6d1241c816962fe5 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE3_SysOpsWrite128_6d1241c816962fe5 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE3_SysOpsWrite128_6d1241c816962fe5
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVALE3_SysOpsWrite128_adcd898f13a55f9e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVALE3_SysOpsWrite128_adcd898f13a55f9e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVALE3_SysOpsWrite128_adcd898f13a55f9e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAAE1IS_SysOpsWrite128_6f38dc04822d7f72 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAAE1IS_SysOpsWrite128_6f38dc04822d7f72 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAAE1IS_SysOpsWrite128_6f38dc04822d7f72
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAAE1IS_SysOpsWrite128_b3b4c6858b271cb2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAAE1IS_SysOpsWrite128_b3b4c6858b271cb2 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAAE1IS_SysOpsWrite128_b3b4c6858b271cb2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAAE1OS_SysOpsWrite128_214fb682d8bbb61c (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAAE1OS_SysOpsWrite128_214fb682d8bbb61c el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAAE1OS_SysOpsWrite128_214fb682d8bbb61c
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAAE1OS_SysOpsWrite128_edb83d9ce2a356a5 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAAE1OS_SysOpsWrite128_edb83d9ce2a356a5 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAAE1OS_SysOpsWrite128_edb83d9ce2a356a5
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAAE1_SysOpsWrite128_221a9e5bd861a7fa (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAAE1_SysOpsWrite128_221a9e5bd861a7fa el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAAE1_SysOpsWrite128_221a9e5bd861a7fa
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAAE1_SysOpsWrite128_b6cdb1aa6c90e3df (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAAE1_SysOpsWrite128_b6cdb1aa6c90e3df el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAAE1_SysOpsWrite128_b6cdb1aa6c90e3df
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAALE1IS_SysOpsWrite128_351b0a0a4456682c (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAALE1IS_SysOpsWrite128_351b0a0a4456682c el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAALE1IS_SysOpsWrite128_351b0a0a4456682c
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAALE1IS_SysOpsWrite128_60f538ade9f32bfe (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAALE1IS_SysOpsWrite128_60f538ade9f32bfe el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAALE1IS_SysOpsWrite128_60f538ade9f32bfe
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAALE1OS_SysOpsWrite128_323a394d866290cd (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAALE1OS_SysOpsWrite128_323a394d866290cd el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAALE1OS_SysOpsWrite128_323a394d866290cd
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAALE1OS_SysOpsWrite128_4c241ac6279d85ce (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAALE1OS_SysOpsWrite128_4c241ac6279d85ce el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAALE1OS_SysOpsWrite128_4c241ac6279d85ce
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAALE1_SysOpsWrite128_9ce40ceffd0fb221 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAALE1_SysOpsWrite128_9ce40ceffd0fb221 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAALE1_SysOpsWrite128_9ce40ceffd0fb221
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAALE1_SysOpsWrite128_ff6dfd8757e0cbb3 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAALE1_SysOpsWrite128_ff6dfd8757e0cbb3 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAALE1_SysOpsWrite128_ff6dfd8757e0cbb3
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE1IS_SysOpsWrite128_3c8e3a9292561f7f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE1IS_SysOpsWrite128_3c8e3a9292561f7f el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE1IS_SysOpsWrite128_3c8e3a9292561f7f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE1IS_SysOpsWrite128_642964df3a972e1f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE1IS_SysOpsWrite128_642964df3a972e1f el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE1IS_SysOpsWrite128_642964df3a972e1f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE1OS_SysOpsWrite128_4fca314b90574242 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE1OS_SysOpsWrite128_4fca314b90574242 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE1OS_SysOpsWrite128_4fca314b90574242
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE1OS_SysOpsWrite128_5f990b510a7de734 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE1OS_SysOpsWrite128_5f990b510a7de734 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE1OS_SysOpsWrite128_5f990b510a7de734
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

