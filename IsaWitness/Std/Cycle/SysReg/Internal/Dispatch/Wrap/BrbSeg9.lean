/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead09
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead10
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead11
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead12
import all IsaWitness.Std.Cycle.Proof.S3SysUnalloc
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.UnallocatedSystemWrite
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import Lean

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open SysOpsW IsaWitness.Std.SimdAccess Decode
attribute [local irreducible] IsaWitness.Std.SimdAccess.el2Sites
variable {W : Footprint} {sX : State}

private theorem undef {H : SailM Unit} (h : ∀ s : State, s.regs.PSTATE.EL = 0#2 →
    H s = .error (.User (.Error_Undefined ())) s) : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) H := by
  intro s hs
  rw [h s (((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0)]
  exact ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using hs.1.1⟩

public theorem brb9_stop (el : BitVec 2) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) (AArch64_AutoGen_SysRegRead__seg9 el 2#2 1#3 8#4 op2 crm t) := by
  simp only [AArch64_AutoGen_SysRegRead__seg9, BitVec.reduceBEq, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_1ffd06111e3a6e95_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_0b650e0ab6d1b44c_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_1c94f14d1fd6245f_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_3ce62e599c7c836c_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_42de11a512022e40_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_6a646a8b097b9662_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_442e3527ac440384_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_5b4b28442256ea43_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_cf9b7af02d181adc_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_52d32e2fdd778cdd_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_843d617412783cba_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_97cc6af3e6810121_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_6c5c1f71c6436b80_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_867cb054c07cff2f_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_e1966593749d3d3f_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_0343a6528d6efd4c_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_7c36b32dfd995b27_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_4a79da6f3039aa0b_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_a985e159abb6644f_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_54e43d4416534fcb_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_5dedf70f29c9772d_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_612f81995305025e_el0 el 2#2 1#3 8#4 op2 crm t)) ?_
  refine g_ite _ (undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_995cc54bcb3d899c_el0 el 2#2 1#3 8#4 op2 crm t)) ?_

  intro s hs
  rw [Decode.unallocatedSysRegAccess_ordinary true _ _ _ _ _ t s (userCtx_of_strong hs.1.1)
    (Or.inr (Or.inl (by decide))) (by decide) (by decide)]
  refine ⟨by simp [AllowedExc, IsUNDEFINED], ?_⟩
  simp only [IsExceptionTaken, Bool.false_eq_true, ↓reduceIte]
  exact execW_same (by rw [BtiStep.bumpsState_regs]; rfl)
    (by rw [bumps_mem']; rfl) (by rw [bumps_tags']) hs.1.1

end IsaWitness.Std.Cycle.Proof.SysGen
