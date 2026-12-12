/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteDbgTdcc
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteDbgOslar
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteDbgTx
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteDbgDtr
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteDbgTrace
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteXPin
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

set_option hygiene false in
local macro "dbg_pre" : tactic => `(tactic| (
  unfold AArch64_SysRegWrite
  refine g_runSME ?_
  simp (config := {decide := true}) only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte, pure_bind, BitVec.reduceBEq, Int.reduceBEq]
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_xread_pin t ht (fun x hxv => ?_)
  refine ge_bind_same (ge_monadLift (g_of_ps pmuCounterMask_ps)) (fun _ => ?_) (fun _ h => le_execW h)
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_xread_pin t ht (fun y hyv => ?_)
  refine ge_bind_same ?_ (fun q => ?_) (fun _ h => le_execW h)
  · split
    · have hn : ¬ GprFixed W t := by
        intro hf
        simp [hxv hf, hyv hf] at *
      refine ge_xread_pin t ht (fun v _ => ?_)
      refine ge_bind_same (ge_monadLift (g_of_ps (ps_xset_mem hWd t ht _ hn))) (fun _ => ?_) (fun _ h => h)
      exact ge_pure _ (fun _ h => h)
    · exact ge_pure _ (fun _ h => h)
  refine ge_bind_same (ge_monadLift (g_of_ps (ps_readReg _))) (fun ps => ?_) (fun _ h => le_execW h)))

public theorem wrapDbg_oslar {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hD : TdccOnAt W sX) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX (AArch64_SysRegWrite 2 0 1 0 4 t) := by
  dbg_pre
  exact ge_oslar_cut _ t _

public theorem wrapDbg_tx {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hD : TdccOnAt W sX) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX (AArch64_SysRegWrite 2 3 0 5 0 t) := by
  dbg_pre
  exact ge_dbgTx_cut _ t (noNormal_DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 hFp ha64 hD _ _ _ _ _ _ t) _

public theorem wrapDbg_dtr {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hD : TdccOnAt W sX) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX (AArch64_SysRegWrite 2 3 0 4 0 t) := by
  dbg_pre
  exact ge_dbgDtr_cut _ t (noNormal_DBGDTR_EL0_SysRegWrite_a660c15660434176 hFp ha64 hD _ _ _ _ _ _ t) _

public theorem wrapDbg_tr8 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hD : TdccOnAt W sX) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX (AArch64_SysRegWrite 2 1 7 8 6 t) := by
  dbg_pre
  exact ge_dbgTrace_cut _ 8#4 (Or.inl rfl) t _

public theorem wrapDbg_tr9 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hD : TdccOnAt W sX) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX (AArch64_SysRegWrite 2 1 7 9 6 t) := by
  dbg_pre
  exact ge_dbgTrace_cut _ 9#4 (Or.inr rfl) t _

end IsaWitness.Std.Cycle.Proof.SysGen
