/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWBase
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Arch.Exception.Internal.Run

/-! # SYS dispatch, part d: operations that raise `Error_Undefined` at EL0

Each `opsW.<op>` is `Ps W sX` of one `AArch64_AutoGen_SysOpsWrite` branch whose EL0 path, after its register
reads and feature queries, raises `Error_Undefined` at the unchanged state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem opsW.TLBI_VAE1IS_SysOpsWrite_c27f5fb50c845520 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE1IS_SysOpsWrite_c27f5fb50c845520 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE1IS_SysOpsWrite_c27f5fb50c845520
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE1OS_SysOpsWrite_7d3a74604ad2dbdf (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE1OS_SysOpsWrite_7d3a74604ad2dbdf el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE1OS_SysOpsWrite_7d3a74604ad2dbdf
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE1OS_SysOpsWrite_8c67238bf7f814e9 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE1OS_SysOpsWrite_8c67238bf7f814e9 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE1OS_SysOpsWrite_8c67238bf7f814e9
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE1_SysOpsWrite_30eaded0ddf7ab9d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE1_SysOpsWrite_30eaded0ddf7ab9d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE1_SysOpsWrite_30eaded0ddf7ab9d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE1_SysOpsWrite_cdcaa8b8b8d87463 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE1_SysOpsWrite_cdcaa8b8b8d87463 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE1_SysOpsWrite_cdcaa8b8b8d87463
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE2IS_SysOpsWrite_b944414311b6f47e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE2IS_SysOpsWrite_b944414311b6f47e el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE2IS_SysOpsWrite_b944414311b6f47e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE2IS_SysOpsWrite_ba6a5005f8e50b0a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE2IS_SysOpsWrite_ba6a5005f8e50b0a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE2IS_SysOpsWrite_ba6a5005f8e50b0a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE2OS_SysOpsWrite_6f840e706adb25b2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE2OS_SysOpsWrite_6f840e706adb25b2 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE2OS_SysOpsWrite_6f840e706adb25b2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE2OS_SysOpsWrite_f8b097ac65738708 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE2OS_SysOpsWrite_f8b097ac65738708 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE2OS_SysOpsWrite_f8b097ac65738708
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE2_SysOpsWrite_23241f5754371907 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE2_SysOpsWrite_23241f5754371907 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE2_SysOpsWrite_23241f5754371907
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE2_SysOpsWrite_ab883e6d7c8e2e48 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE2_SysOpsWrite_ab883e6d7c8e2e48 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE2_SysOpsWrite_ab883e6d7c8e2e48
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE3IS_SysOpsWrite_067b7469c1e1bb6d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE3IS_SysOpsWrite_067b7469c1e1bb6d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE3IS_SysOpsWrite_067b7469c1e1bb6d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE3IS_SysOpsWrite_26beb941bc870811 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE3IS_SysOpsWrite_26beb941bc870811 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE3IS_SysOpsWrite_26beb941bc870811
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE3OS_SysOpsWrite_1c55c5510bb06701 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE3OS_SysOpsWrite_1c55c5510bb06701 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE3OS_SysOpsWrite_1c55c5510bb06701
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE3OS_SysOpsWrite_b1a90c282b7de961 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE3OS_SysOpsWrite_b1a90c282b7de961 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE3OS_SysOpsWrite_b1a90c282b7de961
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE3_SysOpsWrite_41a4620adcceb248 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE3_SysOpsWrite_41a4620adcceb248 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE3_SysOpsWrite_41a4620adcceb248
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE3_SysOpsWrite_de8987d56f578140 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE3_SysOpsWrite_de8987d56f578140 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE3_SysOpsWrite_de8987d56f578140
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE1IS_SysOpsWrite_0978356bc7a2174b (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE1IS_SysOpsWrite_0978356bc7a2174b el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE1IS_SysOpsWrite_0978356bc7a2174b
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE1IS_SysOpsWrite_9c420b123e788777 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE1IS_SysOpsWrite_9c420b123e788777 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE1IS_SysOpsWrite_9c420b123e788777
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE1OS_SysOpsWrite_98a393eb5d247245 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE1OS_SysOpsWrite_98a393eb5d247245 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE1OS_SysOpsWrite_98a393eb5d247245
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE1OS_SysOpsWrite_ea84e7b4286ea314 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE1OS_SysOpsWrite_ea84e7b4286ea314 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE1OS_SysOpsWrite_ea84e7b4286ea314
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE1_SysOpsWrite_21ea80b02f894ffa (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE1_SysOpsWrite_21ea80b02f894ffa el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE1_SysOpsWrite_21ea80b02f894ffa
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE1_SysOpsWrite_a60433fa9400576b (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE1_SysOpsWrite_a60433fa9400576b el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE1_SysOpsWrite_a60433fa9400576b
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE2IS_SysOpsWrite_854ef2fc0be4152d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE2IS_SysOpsWrite_854ef2fc0be4152d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE2IS_SysOpsWrite_854ef2fc0be4152d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE2IS_SysOpsWrite_b0e15fe998e26a14 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE2IS_SysOpsWrite_b0e15fe998e26a14 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE2IS_SysOpsWrite_b0e15fe998e26a14
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE2OS_SysOpsWrite_5e062a952a34f1d1 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE2OS_SysOpsWrite_5e062a952a34f1d1 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE2OS_SysOpsWrite_5e062a952a34f1d1
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE2OS_SysOpsWrite_9fccdf3bc89cf2de (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE2OS_SysOpsWrite_9fccdf3bc89cf2de el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE2OS_SysOpsWrite_9fccdf3bc89cf2de
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE2_SysOpsWrite_2a4e0248c72159b4 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE2_SysOpsWrite_2a4e0248c72159b4 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE2_SysOpsWrite_2a4e0248c72159b4
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE2_SysOpsWrite_2fb1c62ae3ec4f94 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE2_SysOpsWrite_2fb1c62ae3ec4f94 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE2_SysOpsWrite_2fb1c62ae3ec4f94
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE3IS_SysOpsWrite_4c94c8515b6e4dd8 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE3IS_SysOpsWrite_4c94c8515b6e4dd8 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE3IS_SysOpsWrite_4c94c8515b6e4dd8
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE3IS_SysOpsWrite_dae432255a8b0524 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE3IS_SysOpsWrite_dae432255a8b0524 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE3IS_SysOpsWrite_dae432255a8b0524
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE3OS_SysOpsWrite_767bde9c297cce04 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE3OS_SysOpsWrite_767bde9c297cce04 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE3OS_SysOpsWrite_767bde9c297cce04
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE3OS_SysOpsWrite_af6269968bb4ec2c (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE3OS_SysOpsWrite_af6269968bb4ec2c el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE3OS_SysOpsWrite_af6269968bb4ec2c
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE3_SysOpsWrite_6432751b5694bad8 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE3_SysOpsWrite_6432751b5694bad8 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE3_SysOpsWrite_6432751b5694bad8
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VALE3_SysOpsWrite_eb6afd5e3f195389 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VALE3_SysOpsWrite_eb6afd5e3f195389 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VALE3_SysOpsWrite_eb6afd5e3f195389
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLE1IS_SysOpsWrite_8653d883f8306258 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLE1IS_SysOpsWrite_8653d883f8306258 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLE1IS_SysOpsWrite_8653d883f8306258
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLE1IS_SysOpsWrite_b92e6f7b045bcd26 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLE1IS_SysOpsWrite_b92e6f7b045bcd26 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLE1IS_SysOpsWrite_b92e6f7b045bcd26
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLE1OS_SysOpsWrite_71ae489ebaf642d0 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLE1OS_SysOpsWrite_71ae489ebaf642d0 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLE1OS_SysOpsWrite_71ae489ebaf642d0
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLE1OS_SysOpsWrite_9b7b764d81828e24 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLE1OS_SysOpsWrite_9b7b764d81828e24 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLE1OS_SysOpsWrite_9b7b764d81828e24
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLE1_SysOpsWrite_bcd60b78fb7e2b4a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLE1_SysOpsWrite_bcd60b78fb7e2b4a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLE1_SysOpsWrite_bcd60b78fb7e2b4a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLE1_SysOpsWrite_d94c690b16646ffd (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLE1_SysOpsWrite_d94c690b16646ffd el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLE1_SysOpsWrite_d94c690b16646ffd
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLS12E1IS_SysOpsWrite_3dfe7b46e2ce9676 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLS12E1IS_SysOpsWrite_3dfe7b46e2ce9676 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLS12E1IS_SysOpsWrite_3dfe7b46e2ce9676
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLS12E1IS_SysOpsWrite_94de5730f49bdd76 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLS12E1IS_SysOpsWrite_94de5730f49bdd76 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLS12E1IS_SysOpsWrite_94de5730f49bdd76
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLS12E1OS_SysOpsWrite_1c9b124b11d1cf42 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLS12E1OS_SysOpsWrite_1c9b124b11d1cf42 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLS12E1OS_SysOpsWrite_1c9b124b11d1cf42
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLS12E1OS_SysOpsWrite_98d1faaee38ba3a7 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLS12E1OS_SysOpsWrite_98d1faaee38ba3a7 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLS12E1OS_SysOpsWrite_98d1faaee38ba3a7
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLS12E1_SysOpsWrite_04d7802e0a5bffbf (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLS12E1_SysOpsWrite_04d7802e0a5bffbf el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLS12E1_SysOpsWrite_04d7802e0a5bffbf
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VMALLS12E1_SysOpsWrite_252a42c486a42c51 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VMALLS12E1_SysOpsWrite_252a42c486a42c51 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VMALLS12E1_SysOpsWrite_252a42c486a42c51
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

