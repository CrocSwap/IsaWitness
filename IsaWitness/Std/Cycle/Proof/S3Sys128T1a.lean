/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWBase
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Arch.Exception.Internal.Run

/-! # 128-bit system dispatch, part a: operations that raise `Error_Undefined` at EL0 -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem op128.PAR_EL1_SysRegRead128_8206ac7c9b0eef57 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.PAR_EL1_SysRegRead128_8206ac7c9b0eef57 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.PAR_EL1_SysRegRead128_8206ac7c9b0eef57
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.PAR_EL1_SysRegWrite128_e67f3244d494abe6 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.PAR_EL1_SysRegWrite128_e67f3244d494abe6 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.PAR_EL1_SysRegWrite128_e67f3244d494abe6
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.RCWMASK_EL1_SysRegRead128_7c7466f3a5148cfe (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.RCWMASK_EL1_SysRegRead128_7c7466f3a5148cfe el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.RCWMASK_EL1_SysRegRead128_7c7466f3a5148cfe
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.RCWMASK_EL1_SysRegWrite128_b8a59eaf95f35a5f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.RCWMASK_EL1_SysRegWrite128_b8a59eaf95f35a5f el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.RCWMASK_EL1_SysRegWrite128_b8a59eaf95f35a5f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.RCWSMASK_EL1_SysRegRead128_7cac5e35b1fae5f9 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.RCWSMASK_EL1_SysRegRead128_7cac5e35b1fae5f9 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.RCWSMASK_EL1_SysRegRead128_7cac5e35b1fae5f9
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.RCWSMASK_EL1_SysRegWrite128_d70b97b0479af313 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.RCWSMASK_EL1_SysRegWrite128_d70b97b0479af313 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.RCWSMASK_EL1_SysRegWrite128_d70b97b0479af313
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2E1IS_SysOpsWrite128_143f65c3f5ba3d9d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2E1IS_SysOpsWrite128_143f65c3f5ba3d9d el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2E1IS_SysOpsWrite128_143f65c3f5ba3d9d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2E1IS_SysOpsWrite128_18df36996791819c (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2E1IS_SysOpsWrite128_18df36996791819c el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2E1IS_SysOpsWrite128_18df36996791819c
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2E1OS_SysOpsWrite128_27f384221424e41f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2E1OS_SysOpsWrite128_27f384221424e41f el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2E1OS_SysOpsWrite128_27f384221424e41f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2E1OS_SysOpsWrite128_db7744f725bc7991 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2E1OS_SysOpsWrite128_db7744f725bc7991 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2E1OS_SysOpsWrite128_db7744f725bc7991
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2E1_SysOpsWrite128_769364ab2331c0c6 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2E1_SysOpsWrite128_769364ab2331c0c6 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2E1_SysOpsWrite128_769364ab2331c0c6
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2E1_SysOpsWrite128_97574c637b9ec852 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2E1_SysOpsWrite128_97574c637b9ec852 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2E1_SysOpsWrite128_97574c637b9ec852
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2LE1IS_SysOpsWrite128_0a969d7a2aebccaa (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2LE1IS_SysOpsWrite128_0a969d7a2aebccaa el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2LE1IS_SysOpsWrite128_0a969d7a2aebccaa
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2LE1IS_SysOpsWrite128_ddc96d61f96d402c (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2LE1IS_SysOpsWrite128_ddc96d61f96d402c el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2LE1IS_SysOpsWrite128_ddc96d61f96d402c
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2LE1OS_SysOpsWrite128_84c03ae163aa7f64 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2LE1OS_SysOpsWrite128_84c03ae163aa7f64 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2LE1OS_SysOpsWrite128_84c03ae163aa7f64
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2LE1OS_SysOpsWrite128_eb8e7b685976ccc1 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2LE1OS_SysOpsWrite128_eb8e7b685976ccc1 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2LE1OS_SysOpsWrite128_eb8e7b685976ccc1
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2LE1_SysOpsWrite128_0213d7545787eba6 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2LE1_SysOpsWrite128_0213d7545787eba6 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2LE1_SysOpsWrite128_0213d7545787eba6
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_IPAS2LE1_SysOpsWrite128_a67ad741d30f9316 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_IPAS2LE1_SysOpsWrite128_a67ad741d30f9316 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_IPAS2LE1_SysOpsWrite128_a67ad741d30f9316
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2E1IS_SysOpsWrite128_5606c3b58f00738a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2E1IS_SysOpsWrite128_5606c3b58f00738a el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2E1IS_SysOpsWrite128_5606c3b58f00738a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2E1IS_SysOpsWrite128_f1e0663ca68347ee (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2E1IS_SysOpsWrite128_f1e0663ca68347ee el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2E1IS_SysOpsWrite128_f1e0663ca68347ee
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2E1OS_SysOpsWrite128_65e5b4cfbd986df8 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2E1OS_SysOpsWrite128_65e5b4cfbd986df8 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2E1OS_SysOpsWrite128_65e5b4cfbd986df8
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2E1OS_SysOpsWrite128_7ffb607d8c97e12e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2E1OS_SysOpsWrite128_7ffb607d8c97e12e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2E1OS_SysOpsWrite128_7ffb607d8c97e12e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2E1_SysOpsWrite128_00618fa8e6f5ccba (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2E1_SysOpsWrite128_00618fa8e6f5ccba el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2E1_SysOpsWrite128_00618fa8e6f5ccba
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2E1_SysOpsWrite128_027f5860c67e4500 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2E1_SysOpsWrite128_027f5860c67e4500 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2E1_SysOpsWrite128_027f5860c67e4500
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2LE1IS_SysOpsWrite128_86e34ca39816527e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2LE1IS_SysOpsWrite128_86e34ca39816527e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2LE1IS_SysOpsWrite128_86e34ca39816527e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2LE1IS_SysOpsWrite128_e4198c9938d9ac42 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2LE1IS_SysOpsWrite128_e4198c9938d9ac42 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2LE1IS_SysOpsWrite128_e4198c9938d9ac42
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2LE1OS_SysOpsWrite128_1423ee9208f18247 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2LE1OS_SysOpsWrite128_1423ee9208f18247 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2LE1OS_SysOpsWrite128_1423ee9208f18247
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2LE1OS_SysOpsWrite128_cd88b450d0aae1aa (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2LE1OS_SysOpsWrite128_cd88b450d0aae1aa el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2LE1OS_SysOpsWrite128_cd88b450d0aae1aa
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2LE1_SysOpsWrite128_2216f4b378e15ea4 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2LE1_SysOpsWrite128_2216f4b378e15ea4 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2LE1_SysOpsWrite128_2216f4b378e15ea4
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RIPAS2LE1_SysOpsWrite128_6b2d10467902cb52 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RIPAS2LE1_SysOpsWrite128_6b2d10467902cb52 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RIPAS2LE1_SysOpsWrite128_6b2d10467902cb52
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAAE1IS_SysOpsWrite128_137994942d296964 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAAE1IS_SysOpsWrite128_137994942d296964 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAAE1IS_SysOpsWrite128_137994942d296964
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAAE1IS_SysOpsWrite128_e47a2421133341a6 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAAE1IS_SysOpsWrite128_e47a2421133341a6 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAAE1IS_SysOpsWrite128_e47a2421133341a6
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAAE1OS_SysOpsWrite128_4d5abc17d7bbb375 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAAE1OS_SysOpsWrite128_4d5abc17d7bbb375 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAAE1OS_SysOpsWrite128_4d5abc17d7bbb375
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAAE1OS_SysOpsWrite128_6de8b9b690bdbc23 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAAE1OS_SysOpsWrite128_6de8b9b690bdbc23 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAAE1OS_SysOpsWrite128_6de8b9b690bdbc23
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAAE1_SysOpsWrite128_2226e9154de9d452 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAAE1_SysOpsWrite128_2226e9154de9d452 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAAE1_SysOpsWrite128_2226e9154de9d452
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAAE1_SysOpsWrite128_9de89135f49c3abe (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAAE1_SysOpsWrite128_9de89135f49c3abe el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAAE1_SysOpsWrite128_9de89135f49c3abe
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAALE1IS_SysOpsWrite128_216de9de0e6c2edd (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAALE1IS_SysOpsWrite128_216de9de0e6c2edd el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAALE1IS_SysOpsWrite128_216de9de0e6c2edd
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAALE1IS_SysOpsWrite128_b0040cdc6216868a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAALE1IS_SysOpsWrite128_b0040cdc6216868a el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAALE1IS_SysOpsWrite128_b0040cdc6216868a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAALE1OS_SysOpsWrite128_4c5726524a6ca4f1 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAALE1OS_SysOpsWrite128_4c5726524a6ca4f1 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAALE1OS_SysOpsWrite128_4c5726524a6ca4f1
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAALE1OS_SysOpsWrite128_fb31802a92e4d6d3 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAALE1OS_SysOpsWrite128_fb31802a92e4d6d3 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAALE1OS_SysOpsWrite128_fb31802a92e4d6d3
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAALE1_SysOpsWrite128_23742d31e3585c34 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAALE1_SysOpsWrite128_23742d31e3585c34 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAALE1_SysOpsWrite128_23742d31e3585c34
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAALE1_SysOpsWrite128_af1f37b9406d3bd8 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAALE1_SysOpsWrite128_af1f37b9406d3bd8 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAALE1_SysOpsWrite128_af1f37b9406d3bd8
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE1IS_SysOpsWrite128_07c7343c7a06f43b (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE1IS_SysOpsWrite128_07c7343c7a06f43b el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE1IS_SysOpsWrite128_07c7343c7a06f43b
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE1IS_SysOpsWrite128_7b5e59f759169cbe (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE1IS_SysOpsWrite128_7b5e59f759169cbe el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE1IS_SysOpsWrite128_7b5e59f759169cbe
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE1OS_SysOpsWrite128_52f9177ad8036aaf (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE1OS_SysOpsWrite128_52f9177ad8036aaf el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE1OS_SysOpsWrite128_52f9177ad8036aaf
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE1OS_SysOpsWrite128_953ff681e796131f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE1OS_SysOpsWrite128_953ff681e796131f el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE1OS_SysOpsWrite128_953ff681e796131f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_RVAE1_SysOpsWrite128_b52389d29991d886 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_RVAE1_SysOpsWrite128_b52389d29991d886 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_RVAE1_SysOpsWrite128_b52389d29991d886
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

