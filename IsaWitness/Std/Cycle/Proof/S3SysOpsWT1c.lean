/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWBase
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Arch.Exception.Internal.Run

/-! # SYS dispatch, part c: operations that raise `Error_Undefined` at EL0

Each `opsW.<op>` is `Ps W sX` of one `AArch64_AutoGen_SysOpsWrite` branch whose EL0 path, after its register
reads and feature queries, raises `Error_Undefined` at the unchanged state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem opsW.TLBI_RVAALE1_SysOpsWrite_57dbaa0ff0b8fdce (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAALE1_SysOpsWrite_57dbaa0ff0b8fdce el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAALE1_SysOpsWrite_57dbaa0ff0b8fdce
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE1IS_SysOpsWrite_2b703b96d2b79219 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE1IS_SysOpsWrite_2b703b96d2b79219 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE1IS_SysOpsWrite_2b703b96d2b79219
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE1IS_SysOpsWrite_2c882bcfeb863fe7 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE1IS_SysOpsWrite_2c882bcfeb863fe7 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE1IS_SysOpsWrite_2c882bcfeb863fe7
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE1OS_SysOpsWrite_46e21ce75556305b (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE1OS_SysOpsWrite_46e21ce75556305b el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE1OS_SysOpsWrite_46e21ce75556305b
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE1OS_SysOpsWrite_f77553e58265d00e (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE1OS_SysOpsWrite_f77553e58265d00e el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE1OS_SysOpsWrite_f77553e58265d00e
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE1_SysOpsWrite_ab1d44d851006a7d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE1_SysOpsWrite_ab1d44d851006a7d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE1_SysOpsWrite_ab1d44d851006a7d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE1_SysOpsWrite_df0eae7799136807 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE1_SysOpsWrite_df0eae7799136807 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE1_SysOpsWrite_df0eae7799136807
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE2IS_SysOpsWrite_16afb405c0e2ea02 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE2IS_SysOpsWrite_16afb405c0e2ea02 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE2IS_SysOpsWrite_16afb405c0e2ea02
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE2IS_SysOpsWrite_f9126da69ce69c19 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE2IS_SysOpsWrite_f9126da69ce69c19 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE2IS_SysOpsWrite_f9126da69ce69c19
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE2OS_SysOpsWrite_0ebf53e3aa0f8f7f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE2OS_SysOpsWrite_0ebf53e3aa0f8f7f el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE2OS_SysOpsWrite_0ebf53e3aa0f8f7f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE2OS_SysOpsWrite_46b110246aedd461 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE2OS_SysOpsWrite_46b110246aedd461 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE2OS_SysOpsWrite_46b110246aedd461
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE2_SysOpsWrite_ae783e9b4ab84ab2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE2_SysOpsWrite_ae783e9b4ab84ab2 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE2_SysOpsWrite_ae783e9b4ab84ab2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE2_SysOpsWrite_b0982ca76d6c7651 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE2_SysOpsWrite_b0982ca76d6c7651 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE2_SysOpsWrite_b0982ca76d6c7651
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE3IS_SysOpsWrite_61186878beebdd00 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE3IS_SysOpsWrite_61186878beebdd00 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE3IS_SysOpsWrite_61186878beebdd00
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE3IS_SysOpsWrite_e7bda4e5b52e0dd2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE3IS_SysOpsWrite_e7bda4e5b52e0dd2 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE3IS_SysOpsWrite_e7bda4e5b52e0dd2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE3OS_SysOpsWrite_51cc3eac56f81d7f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE3OS_SysOpsWrite_51cc3eac56f81d7f el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE3OS_SysOpsWrite_51cc3eac56f81d7f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE3OS_SysOpsWrite_b68e938dbaed6553 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE3OS_SysOpsWrite_b68e938dbaed6553 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE3OS_SysOpsWrite_b68e938dbaed6553
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE3_SysOpsWrite_9115183869722fc4 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE3_SysOpsWrite_9115183869722fc4 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE3_SysOpsWrite_9115183869722fc4
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVAE3_SysOpsWrite_aa377993d94b4c2a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVAE3_SysOpsWrite_aa377993d94b4c2a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVAE3_SysOpsWrite_aa377993d94b4c2a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE1IS_SysOpsWrite_12cfd4d0d4a6c225 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE1IS_SysOpsWrite_12cfd4d0d4a6c225 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE1IS_SysOpsWrite_12cfd4d0d4a6c225
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE1IS_SysOpsWrite_9c213afe5c766789 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE1IS_SysOpsWrite_9c213afe5c766789 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE1IS_SysOpsWrite_9c213afe5c766789
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE1OS_SysOpsWrite_45c25f2a662eaa2a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE1OS_SysOpsWrite_45c25f2a662eaa2a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE1OS_SysOpsWrite_45c25f2a662eaa2a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE1OS_SysOpsWrite_4e52e85810812d01 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE1OS_SysOpsWrite_4e52e85810812d01 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE1OS_SysOpsWrite_4e52e85810812d01
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE1_SysOpsWrite_21535728b556e5b1 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE1_SysOpsWrite_21535728b556e5b1 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE1_SysOpsWrite_21535728b556e5b1
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE1_SysOpsWrite_cc74fa175b762bc3 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE1_SysOpsWrite_cc74fa175b762bc3 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE1_SysOpsWrite_cc74fa175b762bc3
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE2IS_SysOpsWrite_c832bf01bcbc2cc0 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE2IS_SysOpsWrite_c832bf01bcbc2cc0 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE2IS_SysOpsWrite_c832bf01bcbc2cc0
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE2IS_SysOpsWrite_ca640565cc2dea92 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE2IS_SysOpsWrite_ca640565cc2dea92 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE2IS_SysOpsWrite_ca640565cc2dea92
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE2OS_SysOpsWrite_0b11b74e4b3a3cfe (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE2OS_SysOpsWrite_0b11b74e4b3a3cfe el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE2OS_SysOpsWrite_0b11b74e4b3a3cfe
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE2OS_SysOpsWrite_36a17e51dcbb19d2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE2OS_SysOpsWrite_36a17e51dcbb19d2 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE2OS_SysOpsWrite_36a17e51dcbb19d2
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE2_SysOpsWrite_a051bc1bccde7cd9 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE2_SysOpsWrite_a051bc1bccde7cd9 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE2_SysOpsWrite_a051bc1bccde7cd9
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE2_SysOpsWrite_be8d66432234a830 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE2_SysOpsWrite_be8d66432234a830 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE2_SysOpsWrite_be8d66432234a830
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE3IS_SysOpsWrite_7257c0dcb24e4a80 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE3IS_SysOpsWrite_7257c0dcb24e4a80 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE3IS_SysOpsWrite_7257c0dcb24e4a80
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE3IS_SysOpsWrite_879fb376d7b6807d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE3IS_SysOpsWrite_879fb376d7b6807d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE3IS_SysOpsWrite_879fb376d7b6807d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE3OS_SysOpsWrite_ac643f4910daad7d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE3OS_SysOpsWrite_ac643f4910daad7d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE3OS_SysOpsWrite_ac643f4910daad7d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE3OS_SysOpsWrite_bdb9e7fcdda16e82 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE3OS_SysOpsWrite_bdb9e7fcdda16e82 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE3OS_SysOpsWrite_bdb9e7fcdda16e82
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE3_SysOpsWrite_14a8b6cb081a1329 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE3_SysOpsWrite_14a8b6cb081a1329 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE3_SysOpsWrite_14a8b6cb081a1329
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_RVALE3_SysOpsWrite_c0f76daa7c4a5790 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_RVALE3_SysOpsWrite_c0f76daa7c4a5790 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_RVALE3_SysOpsWrite_c0f76daa7c4a5790
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAAE1IS_SysOpsWrite_b0e95e7b2139780d (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAAE1IS_SysOpsWrite_b0e95e7b2139780d el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAAE1IS_SysOpsWrite_b0e95e7b2139780d
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAAE1IS_SysOpsWrite_c037245209e28a04 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAAE1IS_SysOpsWrite_c037245209e28a04 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAAE1IS_SysOpsWrite_c037245209e28a04
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAAE1OS_SysOpsWrite_c65f7d2b6a47a2f3 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAAE1OS_SysOpsWrite_c65f7d2b6a47a2f3 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAAE1OS_SysOpsWrite_c65f7d2b6a47a2f3
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAAE1OS_SysOpsWrite_e3dbcbfec1559aff (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAAE1OS_SysOpsWrite_e3dbcbfec1559aff el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAAE1OS_SysOpsWrite_e3dbcbfec1559aff
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAAE1_SysOpsWrite_155f359039903b2f (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAAE1_SysOpsWrite_155f359039903b2f el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAAE1_SysOpsWrite_155f359039903b2f
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAAE1_SysOpsWrite_2fa40a87479f02d6 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAAE1_SysOpsWrite_2fa40a87479f02d6 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAAE1_SysOpsWrite_2fa40a87479f02d6
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAALE1IS_SysOpsWrite_210660f1a7d14921 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAALE1IS_SysOpsWrite_210660f1a7d14921 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAALE1IS_SysOpsWrite_210660f1a7d14921
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAALE1IS_SysOpsWrite_74cf3deb93f9c490 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAALE1IS_SysOpsWrite_74cf3deb93f9c490 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAALE1IS_SysOpsWrite_74cf3deb93f9c490
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAALE1OS_SysOpsWrite_0f5703d12bddab98 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAALE1OS_SysOpsWrite_0f5703d12bddab98 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAALE1OS_SysOpsWrite_0f5703d12bddab98
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAALE1OS_SysOpsWrite_29989c3f4da9352a (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAALE1OS_SysOpsWrite_29989c3f4da9352a el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAALE1OS_SysOpsWrite_29989c3f4da9352a
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAALE1_SysOpsWrite_51c1b09ad1bac112 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAALE1_SysOpsWrite_51c1b09ad1bac112 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAALE1_SysOpsWrite_51c1b09ad1bac112
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAALE1_SysOpsWrite_a96cfc69a6f87bef (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAALE1_SysOpsWrite_a96cfc69a6f87bef el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAALE1_SysOpsWrite_a96cfc69a6f87bef
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

theorem opsW.TLBI_VAE1IS_SysOpsWrite_4976b291164ac150 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Ps W sX (ArmFull.Functions.TLBI_VAE1IS_SysOpsWrite_4976b291164ac150 el op0 op1 crn op2 crm t) :=
  ps_undef fun s hs => by
    have hel := el0_beq (el0_of_strong hs)
    unfold ArmFull.Functions.TLBI_VAE1IS_SysOpsWrite_4976b291164ac150
    repeat (first | refine (bind_ok (feature_run _ _)).trans ?_ | refine (bind_ok (Exception.edscr_read_run _)).trans ?_ | refine (bind_ok rfl).trans ?_)
    first | exact ite_throw_pos hel rfl | exact ite_either rfl (ite_throw_pos hel rfl)

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

