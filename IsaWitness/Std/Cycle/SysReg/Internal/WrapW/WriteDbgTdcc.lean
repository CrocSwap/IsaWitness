/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.DbgdtrWTdcc
import IsaWitness.Std.Cycle.Proof.DcVa.El2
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

public theorem noNormal_DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 {W : Footprint} {sX : State}
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hD : TdccOnAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 el op0 op1 crn op2 crm t) := by
  unfold DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254
  refine g_readPSTATE_bind (fun s hs => ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0) (fun ps hp => ?_)
  refine g_readMDSCR_tdcc_bind hD (fun md hm => ?_)
  iterate 3 refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  refine g_halted_bind ?_
  simp only [Bool.false_eq_true, hp, EL0, hm, beq_self_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine g_bind_el2Enabled (fun b hb => ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)
  · simp only [↓reduceIte, bind_assoc, pure_bind]
    refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
    split
    · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (trapTarget_of_el2 hb)
    · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)

public theorem noNormal_DBGDTR_EL0_SysRegWrite_a660c15660434176 {W : Footprint} {sX : State}
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hD : TdccOnAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (DBGDTR_EL0_SysRegWrite_a660c15660434176 el op0 op1 crn op2 crm t) := by
  unfold DBGDTR_EL0_SysRegWrite_a660c15660434176
  refine g_readPSTATE_bind (fun s hs => ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0) (fun ps hp => ?_)
  refine g_readMDSCR_tdcc_bind hD (fun md hm => ?_)
  iterate 3 refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  refine g_halted_bind ?_
  simp only [Bool.false_eq_true, hp, EL0, hm, beq_self_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine g_bind_el2Enabled (fun b hb => ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)
  · simp only [↓reduceIte, bind_assoc, pure_bind]
    refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
    split
    · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (trapTarget_of_el2 hb)
    · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)
end IsaWitness.Std.Cycle.Proof.SysGen
