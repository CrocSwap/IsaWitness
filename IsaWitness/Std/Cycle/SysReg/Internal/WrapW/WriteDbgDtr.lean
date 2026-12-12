/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

private theorem missOrHit0 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg0 el 2#2 3#3 0#4 0#3 4#4 t =
    pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg0, ↓reduceIte]

private theorem missOrHit1 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg1 el 2#2 3#3 0#4 0#3 4#4 t =
    pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg1, ↓reduceIte]

private theorem missOrHit2 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg2 el 2#2 3#3 0#4 0#3 4#4 t =
    pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg2, ↓reduceIte]

private theorem missOrHit3 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg3 el 2#2 3#3 0#4 0#3 4#4 t =
    pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg3, ↓reduceIte]

private theorem missOrHit4 (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite__seg4 el 2#2 3#3 0#4 0#3 4#4 t =
    (do DBGDTR_EL0_SysRegWrite_a660c15660434176 el 2#2 3#3 0#4 0#3 4#4 t; pure false) := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg4, ↓reduceIte]

public theorem ge_dbgDtr_cut {W : Footprint} {sX : State} {ε β : Type} (el : BitVec 2) (t : Int)
    (h : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (DBGDTR_EL0_SysRegWrite_a660c15660434176 el 2#2 3#3 0#4 0#3 4#4 t))
    (k : Unit → SailME ε β) :
    GE (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegWrite el 2#2 3#3 0#4 0#3 4#4 t) >>= k) := by
  refine ge_bind (Is := fun _ => False) (ge_monadLift ?_) (fun _ _ h => h.elim) (fun _ h => h.elim)
  unfold AArch64_AutoGen_SysRegWrite
  rw [missOrHit0]
  refine g_pure_bind true (g_ite_pos rfl ?_)
  rw [missOrHit1]
  refine g_pure_bind true (g_ite_pos rfl ?_)
  rw [missOrHit2]
  refine g_pure_bind true (g_ite_pos rfl ?_)
  rw [missOrHit3]
  refine g_pure_bind true (g_ite_pos rfl ?_)
  rw [missOrHit4]
  exact g_bind (Is := fun _ => False) (g_bind (Is := fun _ => False) h (fun _ _ h => h.elim)) (fun _ _ h => h.elim)

end IsaWitness.Std.Cycle.Proof.SysGen
