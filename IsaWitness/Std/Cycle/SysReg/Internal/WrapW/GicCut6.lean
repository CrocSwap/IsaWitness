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
    AArch64_AutoGen_SysRegWrite__seg0 el 3#2 0#3 12#4 7#3 12#4 t =
    (do ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3 el 3#2 0#3 12#4 7#3 12#4 t; pure false) := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg0, ↓reduceIte]

public theorem ge_crn12_cut6 {W : Footprint} {sX : State} {ε β : Type} (el : BitVec 2) (t : Int)
    (k : Unit → SailME ε β) :
    GE (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegWrite el 3#2 0#3 12#4 7#3 12#4 t) >>= k) := by
  refine ge_bind (Is := fun _ => False) (ge_monadLift ?_) (fun _ _ h => h.elim) (fun _ h => h.elim)
  unfold AArch64_AutoGen_SysRegWrite
  rw [seg0]
  refine g_bind (Is := fun _ => False) (g_bind (Is := fun _ => False) ?_ (fun _ _ h => h.elim)) (fun _ _ h => h.elim)
  unfold ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3
  repeat' sys_step
  all_goals first | exact gic_edscr | exact gic_sre | exact gic_undef

end IsaWitness.Std.Cycle.Proof.SysGen
