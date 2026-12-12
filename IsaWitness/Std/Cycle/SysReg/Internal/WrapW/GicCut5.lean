/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.GicWeak
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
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

private theorem seg0 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg0 el 3#2 0#3 12#4 6#3 12#4 t =
    pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg0, ↓reduceIte]

private theorem seg1 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg1 el 3#2 0#3 12#4 6#3 12#4 t =
    pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg1, ↓reduceIte]

private theorem seg2 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg2 el 3#2 0#3 12#4 6#3 12#4 t =
    pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg2, ↓reduceIte]

private theorem seg3 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg3 el 3#2 0#3 12#4 6#3 12#4 t =
    pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg3, ↓reduceIte]

private theorem seg4 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg4 el 3#2 0#3 12#4 6#3 12#4 t =
    (do ICC_IGRPEN0_EL1_SysRegWrite_dcea5bb07e468846 el 3#2 0#3 12#4 6#3 12#4 t; pure false) := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg4, ↓reduceIte]

public theorem ge_crn12_cut5 {W : Footprint} {sX : State} {ε β : Type} (el : BitVec 2) (t : Int)
    (k : Unit → SailME ε β) :
    GE (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegWrite el 3#2 0#3 12#4 6#3 12#4 t) >>= k) := by
  refine ge_bind (Is := fun _ => False) (ge_monadLift ?_) (fun _ _ h => h.elim) (fun _ h => h.elim)
  unfold AArch64_AutoGen_SysRegWrite
  rw [seg0]
  refine g_pure_bind true (g_ite_pos rfl ?_)
  rw [seg1]
  refine g_pure_bind true (g_ite_pos rfl ?_)
  rw [seg2]
  refine g_pure_bind true (g_ite_pos rfl ?_)
  rw [seg3]
  refine g_pure_bind true (g_ite_pos rfl ?_)
  rw [seg4]
  refine g_bind (Is := fun _ => False) (g_bind (Is := fun _ => False) ?_ (fun _ _ h => h.elim)) (fun _ _ h => h.elim)
  unfold ICC_IGRPEN0_EL1_SysRegWrite_dcea5bb07e468846
  repeat' sys_step
  all_goals first | exact gic_edscr | exact gic_sre | exact gic_undef

end IsaWitness.Std.Cycle.Proof.SysGen
