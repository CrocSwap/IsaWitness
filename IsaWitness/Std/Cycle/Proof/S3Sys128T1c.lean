/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWBase
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Arch.Exception.Internal.Run

/-! # 128-bit system dispatch, part c: operations that raise `Error_Undefined` at EL0 -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem op128.TLBIP_VAE1_SysOpsWrite128_269036cb186b79de (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE1_SysOpsWrite128_269036cb186b79de el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE1_SysOpsWrite128_269036cb186b79de
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE1_SysOpsWrite128_2afef2540faab1fa (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE1_SysOpsWrite128_2afef2540faab1fa el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE1_SysOpsWrite128_2afef2540faab1fa
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE2IS_SysOpsWrite128_def0db16c10c82b4 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE2IS_SysOpsWrite128_def0db16c10c82b4 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE2IS_SysOpsWrite128_def0db16c10c82b4
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE2IS_SysOpsWrite128_ed37b404a865a78e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE2IS_SysOpsWrite128_ed37b404a865a78e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE2IS_SysOpsWrite128_ed37b404a865a78e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE2OS_SysOpsWrite128_9f4cafd772ff7049 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE2OS_SysOpsWrite128_9f4cafd772ff7049 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE2OS_SysOpsWrite128_9f4cafd772ff7049
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE2OS_SysOpsWrite128_a8e74684c20ce76a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE2OS_SysOpsWrite128_a8e74684c20ce76a el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE2OS_SysOpsWrite128_a8e74684c20ce76a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE2_SysOpsWrite128_6e51a4b4d32de64a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE2_SysOpsWrite128_6e51a4b4d32de64a el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE2_SysOpsWrite128_6e51a4b4d32de64a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE2_SysOpsWrite128_cf1b5c7d72a7a1dc (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE2_SysOpsWrite128_cf1b5c7d72a7a1dc el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE2_SysOpsWrite128_cf1b5c7d72a7a1dc
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE3IS_SysOpsWrite128_41a3b7f5eb2783af (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE3IS_SysOpsWrite128_41a3b7f5eb2783af el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE3IS_SysOpsWrite128_41a3b7f5eb2783af
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE3IS_SysOpsWrite128_436ad5bd6c95d188 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE3IS_SysOpsWrite128_436ad5bd6c95d188 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE3IS_SysOpsWrite128_436ad5bd6c95d188
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE3OS_SysOpsWrite128_0bd4cb2b344ca9a6 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE3OS_SysOpsWrite128_0bd4cb2b344ca9a6 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE3OS_SysOpsWrite128_0bd4cb2b344ca9a6
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE3OS_SysOpsWrite128_7791c494d2ef59ef (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE3OS_SysOpsWrite128_7791c494d2ef59ef el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE3OS_SysOpsWrite128_7791c494d2ef59ef
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE3_SysOpsWrite128_2fd14fc00c09a0fd (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE3_SysOpsWrite128_2fd14fc00c09a0fd el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE3_SysOpsWrite128_2fd14fc00c09a0fd
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VAE3_SysOpsWrite128_46537a58be020b54 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VAE3_SysOpsWrite128_46537a58be020b54 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VAE3_SysOpsWrite128_46537a58be020b54
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE1IS_SysOpsWrite128_b7a50d0df5ca047e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE1IS_SysOpsWrite128_b7a50d0df5ca047e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE1IS_SysOpsWrite128_b7a50d0df5ca047e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE1IS_SysOpsWrite128_e79fa2efd56cba22 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE1IS_SysOpsWrite128_e79fa2efd56cba22 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE1IS_SysOpsWrite128_e79fa2efd56cba22
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE1OS_SysOpsWrite128_3cce7186e158fbef (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE1OS_SysOpsWrite128_3cce7186e158fbef el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE1OS_SysOpsWrite128_3cce7186e158fbef
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE1OS_SysOpsWrite128_3dad834e560485db (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE1OS_SysOpsWrite128_3dad834e560485db el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE1OS_SysOpsWrite128_3dad834e560485db
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE1_SysOpsWrite128_5f40ee04803f7fa0 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE1_SysOpsWrite128_5f40ee04803f7fa0 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE1_SysOpsWrite128_5f40ee04803f7fa0
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE1_SysOpsWrite128_eee3bc60168bedcf (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE1_SysOpsWrite128_eee3bc60168bedcf el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE1_SysOpsWrite128_eee3bc60168bedcf
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE2IS_SysOpsWrite128_678498d40a585a6e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE2IS_SysOpsWrite128_678498d40a585a6e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE2IS_SysOpsWrite128_678498d40a585a6e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE2IS_SysOpsWrite128_78fde03af9aaffc2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE2IS_SysOpsWrite128_78fde03af9aaffc2 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE2IS_SysOpsWrite128_78fde03af9aaffc2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE2OS_SysOpsWrite128_843e0c96a4c62b9d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE2OS_SysOpsWrite128_843e0c96a4c62b9d el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE2OS_SysOpsWrite128_843e0c96a4c62b9d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE2OS_SysOpsWrite128_a461faf4d3b82a3e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE2OS_SysOpsWrite128_a461faf4d3b82a3e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE2OS_SysOpsWrite128_a461faf4d3b82a3e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE2_SysOpsWrite128_9b47499d61569e08 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE2_SysOpsWrite128_9b47499d61569e08 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE2_SysOpsWrite128_9b47499d61569e08
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE2_SysOpsWrite128_ad7af3eba7e26934 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE2_SysOpsWrite128_ad7af3eba7e26934 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE2_SysOpsWrite128_ad7af3eba7e26934
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE3IS_SysOpsWrite128_c86e34b8232f3903 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE3IS_SysOpsWrite128_c86e34b8232f3903 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE3IS_SysOpsWrite128_c86e34b8232f3903
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE3IS_SysOpsWrite128_df84b0484150f9e9 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE3IS_SysOpsWrite128_df84b0484150f9e9 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE3IS_SysOpsWrite128_df84b0484150f9e9
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE3OS_SysOpsWrite128_e22bb7777364db32 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE3OS_SysOpsWrite128_e22bb7777364db32 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE3OS_SysOpsWrite128_e22bb7777364db32
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE3OS_SysOpsWrite128_f558b9d9636e92e8 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE3OS_SysOpsWrite128_f558b9d9636e92e8 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE3OS_SysOpsWrite128_f558b9d9636e92e8
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE3_SysOpsWrite128_48fc2e32848138c0 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE3_SysOpsWrite128_48fc2e32848138c0 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE3_SysOpsWrite128_48fc2e32848138c0
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TLBIP_VALE3_SysOpsWrite128_da83d084586f123a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TLBIP_VALE3_SysOpsWrite128_da83d084586f123a el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBIP_VALE3_SysOpsWrite128_da83d084586f123a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR0_EL1_SysRegRead128_e74a87d5451e7769 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR0_EL1_SysRegRead128_e74a87d5451e7769 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR0_EL1_SysRegRead128_e74a87d5451e7769
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR0_EL1_SysRegRead128_ef7a13f49fb9674d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR0_EL1_SysRegRead128_ef7a13f49fb9674d el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR0_EL1_SysRegRead128_ef7a13f49fb9674d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR0_EL1_SysRegWrite128_66ee61de597f133e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR0_EL1_SysRegWrite128_66ee61de597f133e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR0_EL1_SysRegWrite128_66ee61de597f133e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR0_EL1_SysRegWrite128_8ea27f288a4b152e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR0_EL1_SysRegWrite128_8ea27f288a4b152e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR0_EL1_SysRegWrite128_8ea27f288a4b152e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR0_EL2_SysRegRead128_05dc18b820cc86b7 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR0_EL2_SysRegRead128_05dc18b820cc86b7 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR0_EL2_SysRegRead128_05dc18b820cc86b7
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR0_EL2_SysRegWrite128_db720477dd35bd78 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR0_EL2_SysRegWrite128_db720477dd35bd78 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR0_EL2_SysRegWrite128_db720477dd35bd78
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR1_EL1_SysRegRead128_16388106e031d578 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR1_EL1_SysRegRead128_16388106e031d578 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR1_EL1_SysRegRead128_16388106e031d578
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR1_EL1_SysRegWrite128_d20c29029eb4ed94 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR1_EL1_SysRegWrite128_d20c29029eb4ed94 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR1_EL1_SysRegWrite128_d20c29029eb4ed94
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR1_EL2_SysRegRead128_712360e50061655a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR1_EL2_SysRegRead128_712360e50061655a el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR1_EL2_SysRegRead128_712360e50061655a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR1_EL2_SysRegRead128_ae708511fcb38e92 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR1_EL2_SysRegRead128_ae708511fcb38e92 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR1_EL2_SysRegRead128_ae708511fcb38e92
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR1_EL2_SysRegWrite128_4bfd1913f2c26b7d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR1_EL2_SysRegWrite128_4bfd1913f2c26b7d el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR1_EL2_SysRegWrite128_4bfd1913f2c26b7d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.TTBR1_EL2_SysRegWrite128_c87556637100112b (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.TTBR1_EL2_SysRegWrite128_c87556637100112b el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TTBR1_EL2_SysRegWrite128_c87556637100112b
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.VTTBR_EL2_SysRegRead128_a9b3226c12a0e07e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.VTTBR_EL2_SysRegRead128_a9b3226c12a0e07e el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.VTTBR_EL2_SysRegRead128_a9b3226c12a0e07e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem op128.VTTBR_EL2_SysRegWrite128_3ec09d9d33270957 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t t2 : Int) : Ps W sX (ArmFull.Functions.VTTBR_EL2_SysRegWrite128_3ec09d9d33270957 el op0 op1 crn op2 crm t t2) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.VTTBR_EL2_SysRegWrite128_3ec09d9d33270957
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

