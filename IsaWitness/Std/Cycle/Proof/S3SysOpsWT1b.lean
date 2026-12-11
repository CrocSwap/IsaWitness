/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWBase
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Arch.Exception.Internal.Run

/-! # SYS dispatch, part b: operations that raise `Error_Undefined` at EL0

Each `opsW.<op>` is `Ps W sX` of one `AArch64_AutoGen_SysOpsWrite` branch whose EL0 path, after its register
reads and feature queries, raises `Error_Undefined` at the unchanged state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem opsW.TLBI_ALLE3IS_SysOpsWrite_f68dcd86f3998afd (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE3IS_SysOpsWrite_f68dcd86f3998afd el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE3IS_SysOpsWrite_f68dcd86f3998afd
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE3OS_SysOpsWrite_7d60d9e9832a86fc (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE3OS_SysOpsWrite_7d60d9e9832a86fc el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE3OS_SysOpsWrite_7d60d9e9832a86fc
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE3OS_SysOpsWrite_f5180bd2c6904111 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE3OS_SysOpsWrite_f5180bd2c6904111 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE3OS_SysOpsWrite_f5180bd2c6904111
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE3_SysOpsWrite_154b769b60a9a83a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE3_SysOpsWrite_154b769b60a9a83a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE3_SysOpsWrite_154b769b60a9a83a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ALLE3_SysOpsWrite_f67a5db4b11c6ca5 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ALLE3_SysOpsWrite_f67a5db4b11c6ca5 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ALLE3_SysOpsWrite_f67a5db4b11c6ca5
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ASIDE1IS_SysOpsWrite_15d557e1f93ce504 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ASIDE1IS_SysOpsWrite_15d557e1f93ce504 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ASIDE1IS_SysOpsWrite_15d557e1f93ce504
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ASIDE1IS_SysOpsWrite_3a685bcc71f41a1f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ASIDE1IS_SysOpsWrite_3a685bcc71f41a1f el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ASIDE1IS_SysOpsWrite_3a685bcc71f41a1f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ASIDE1OS_SysOpsWrite_5c902fb0e3a0ba5e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ASIDE1OS_SysOpsWrite_5c902fb0e3a0ba5e el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ASIDE1OS_SysOpsWrite_5c902fb0e3a0ba5e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ASIDE1OS_SysOpsWrite_c650faaab3ae9387 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ASIDE1OS_SysOpsWrite_c650faaab3ae9387 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ASIDE1OS_SysOpsWrite_c650faaab3ae9387
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ASIDE1_SysOpsWrite_06d13305aa0971fa (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ASIDE1_SysOpsWrite_06d13305aa0971fa el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ASIDE1_SysOpsWrite_06d13305aa0971fa
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_ASIDE1_SysOpsWrite_43318f45323f6d95 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_ASIDE1_SysOpsWrite_43318f45323f6d95 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_ASIDE1_SysOpsWrite_43318f45323f6d95
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2E1IS_SysOpsWrite_4c58dae59e564c5f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2E1IS_SysOpsWrite_4c58dae59e564c5f el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2E1IS_SysOpsWrite_4c58dae59e564c5f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2E1IS_SysOpsWrite_ccc65f430a044914 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2E1IS_SysOpsWrite_ccc65f430a044914 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2E1IS_SysOpsWrite_ccc65f430a044914
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2E1OS_SysOpsWrite_309d90a600b530a7 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2E1OS_SysOpsWrite_309d90a600b530a7 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2E1OS_SysOpsWrite_309d90a600b530a7
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2E1OS_SysOpsWrite_39b2c10069047b39 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2E1OS_SysOpsWrite_39b2c10069047b39 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2E1OS_SysOpsWrite_39b2c10069047b39
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2E1_SysOpsWrite_97895c8e9b4d80f7 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2E1_SysOpsWrite_97895c8e9b4d80f7 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2E1_SysOpsWrite_97895c8e9b4d80f7
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2E1_SysOpsWrite_b3136916ac77cb10 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2E1_SysOpsWrite_b3136916ac77cb10 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2E1_SysOpsWrite_b3136916ac77cb10
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2LE1IS_SysOpsWrite_48fbca66415d71e4 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2LE1IS_SysOpsWrite_48fbca66415d71e4 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2LE1IS_SysOpsWrite_48fbca66415d71e4
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2LE1IS_SysOpsWrite_9d56cb10a3da298e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2LE1IS_SysOpsWrite_9d56cb10a3da298e el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2LE1IS_SysOpsWrite_9d56cb10a3da298e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2LE1OS_SysOpsWrite_41165e80f36dc5fa (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2LE1OS_SysOpsWrite_41165e80f36dc5fa el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2LE1OS_SysOpsWrite_41165e80f36dc5fa
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2LE1OS_SysOpsWrite_f065e8faf0d6b28c (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2LE1OS_SysOpsWrite_f065e8faf0d6b28c el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2LE1OS_SysOpsWrite_f065e8faf0d6b28c
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2LE1_SysOpsWrite_78a7997e8d77efab (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2LE1_SysOpsWrite_78a7997e8d77efab el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2LE1_SysOpsWrite_78a7997e8d77efab
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_IPAS2LE1_SysOpsWrite_cf8d18b6c0e5014a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_IPAS2LE1_SysOpsWrite_cf8d18b6c0e5014a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_IPAS2LE1_SysOpsWrite_cf8d18b6c0e5014a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_PAALLOS_SysOpsWrite_b02935bd045e4472 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_PAALLOS_SysOpsWrite_b02935bd045e4472 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_PAALLOS_SysOpsWrite_b02935bd045e4472
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_PAALL_SysOpsWrite_30c81768c02bd90b (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_PAALL_SysOpsWrite_30c81768c02bd90b el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_PAALL_SysOpsWrite_30c81768c02bd90b
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2E1IS_SysOpsWrite_7f8b016dbe13814c (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2E1IS_SysOpsWrite_7f8b016dbe13814c el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2E1IS_SysOpsWrite_7f8b016dbe13814c
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2E1IS_SysOpsWrite_f517d8205e0bc7df (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2E1IS_SysOpsWrite_f517d8205e0bc7df el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2E1IS_SysOpsWrite_f517d8205e0bc7df
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2E1OS_SysOpsWrite_2c91dee891ab3686 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2E1OS_SysOpsWrite_2c91dee891ab3686 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2E1OS_SysOpsWrite_2c91dee891ab3686
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2E1OS_SysOpsWrite_ed6e64c76758f7a2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2E1OS_SysOpsWrite_ed6e64c76758f7a2 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2E1OS_SysOpsWrite_ed6e64c76758f7a2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2E1_SysOpsWrite_1f3af7628a95cec3 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2E1_SysOpsWrite_1f3af7628a95cec3 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2E1_SysOpsWrite_1f3af7628a95cec3
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2E1_SysOpsWrite_49a01b03635148d3 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2E1_SysOpsWrite_49a01b03635148d3 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2E1_SysOpsWrite_49a01b03635148d3
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2LE1IS_SysOpsWrite_34cdbedbc256d566 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2LE1IS_SysOpsWrite_34cdbedbc256d566 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2LE1IS_SysOpsWrite_34cdbedbc256d566
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2LE1IS_SysOpsWrite_73eb52c0eda77b8c (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2LE1IS_SysOpsWrite_73eb52c0eda77b8c el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2LE1IS_SysOpsWrite_73eb52c0eda77b8c
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2LE1OS_SysOpsWrite_54085ab636364748 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2LE1OS_SysOpsWrite_54085ab636364748 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2LE1OS_SysOpsWrite_54085ab636364748
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2LE1OS_SysOpsWrite_d4ca3cdc19ea21bb (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2LE1OS_SysOpsWrite_d4ca3cdc19ea21bb el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2LE1OS_SysOpsWrite_d4ca3cdc19ea21bb
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2LE1_SysOpsWrite_360bee3e5adad3b9 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2LE1_SysOpsWrite_360bee3e5adad3b9 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2LE1_SysOpsWrite_360bee3e5adad3b9
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RIPAS2LE1_SysOpsWrite_643a317b5666a6f1 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RIPAS2LE1_SysOpsWrite_643a317b5666a6f1 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RIPAS2LE1_SysOpsWrite_643a317b5666a6f1
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RPALOS_SysOpsWrite_a11d11817d32a6eb (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RPALOS_SysOpsWrite_a11d11817d32a6eb el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RPALOS_SysOpsWrite_a11d11817d32a6eb
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RPAOS_SysOpsWrite_a15697b49d6ed58f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RPAOS_SysOpsWrite_a15697b49d6ed58f el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RPAOS_SysOpsWrite_a15697b49d6ed58f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAAE1IS_SysOpsWrite_18faceee87b47845 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAAE1IS_SysOpsWrite_18faceee87b47845 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAAE1IS_SysOpsWrite_18faceee87b47845
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAAE1IS_SysOpsWrite_1ddd15964002c062 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAAE1IS_SysOpsWrite_1ddd15964002c062 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAAE1IS_SysOpsWrite_1ddd15964002c062
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAAE1OS_SysOpsWrite_b1f4b958ef6b7447 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAAE1OS_SysOpsWrite_b1f4b958ef6b7447 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAAE1OS_SysOpsWrite_b1f4b958ef6b7447
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAAE1OS_SysOpsWrite_c9ef60d478317354 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAAE1OS_SysOpsWrite_c9ef60d478317354 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAAE1OS_SysOpsWrite_c9ef60d478317354
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAAE1_SysOpsWrite_801459dbccf15998 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAAE1_SysOpsWrite_801459dbccf15998 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAAE1_SysOpsWrite_801459dbccf15998
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAAE1_SysOpsWrite_acd078309ca68103 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAAE1_SysOpsWrite_acd078309ca68103 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAAE1_SysOpsWrite_acd078309ca68103
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAALE1IS_SysOpsWrite_32a7dfc802182d9a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAALE1IS_SysOpsWrite_32a7dfc802182d9a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAALE1IS_SysOpsWrite_32a7dfc802182d9a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAALE1IS_SysOpsWrite_5a66384446cc9c01 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAALE1IS_SysOpsWrite_5a66384446cc9c01 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAALE1IS_SysOpsWrite_5a66384446cc9c01
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAALE1OS_SysOpsWrite_a50e7acf9414f0e5 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAALE1OS_SysOpsWrite_a50e7acf9414f0e5 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAALE1OS_SysOpsWrite_a50e7acf9414f0e5
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAALE1OS_SysOpsWrite_e3ba04498a146810 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAALE1OS_SysOpsWrite_e3ba04498a146810 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAALE1OS_SysOpsWrite_e3ba04498a146810
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAALE1_SysOpsWrite_2add4c21d48f4ea4 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAALE1_SysOpsWrite_2add4c21d48f4ea4 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAALE1_SysOpsWrite_2add4c21d48f4ea4
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

