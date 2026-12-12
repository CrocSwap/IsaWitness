/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

open SysOpsW IsaWitness.Std.SimdAccess
attribute [local irreducible] IsaWitness.Std.SimdAccess.el2Sites

private theorem trace_miss (el : BitVec 2) (crm : BitVec 4) (hc : crm = 8#4 ∨ crm = 9#4) (t : Int) :
    AArch64_AutoGen_SysRegWrite el 2#2 1#3 7#4 6#3 crm t =
    AArch64_UnallocatedSysRegAccess 2#2 1#3 7#4 6#3 crm false t := by
  rcases hc with rfl | rfl
  all_goals simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite,
    AArch64_AutoGen_SysRegWrite__seg0, AArch64_AutoGen_SysRegWrite__seg1,
    AArch64_AutoGen_SysRegWrite__seg2, AArch64_AutoGen_SysRegWrite__seg3,
    AArch64_AutoGen_SysRegWrite__seg4, AArch64_AutoGen_SysRegWrite__seg5,
    AArch64_AutoGen_SysRegWrite__seg6, AArch64_AutoGen_SysRegWrite__seg7, ↓reduceIte, pure_bind]

public theorem ge_dbgTrace_cut {W : Footprint} {sX : State} {ε β : Type} (el : BitVec 2)
    (crm : BitVec 4) (hc : crm = 8#4 ∨ crm = 9#4) (t : Int) (k : Unit → SailME ε β) :
    GE (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegWrite el 2#2 1#3 7#4 6#3 crm t) >>= k) := by
  refine ge_bind (Is := fun _ => False) (ge_monadLift ?_) (fun _ _ h => h.elim) (fun _ h => h.elim)
  rw [trace_miss el crm hc t]
  intro s hs
  rw [Decode.unallocatedSysRegAccess_ordinary false _ _ _ _ _ t s (userCtx_of_strong hs.1.1)
    (Or.inl rfl) (by decide) (by decide)]
  refine ⟨by simp [AllowedExc, IsUNDEFINED], ?_⟩
  simp only [IsExceptionTaken, Bool.false_eq_true, ↓reduceIte]
  exact execW_same (by rw [BtiStep.bumpsState_regs]; rfl)
    (by rw [bumps_mem']; rfl) (by rw [bumps_tags']) hs.1.1

end IsaWitness.Std.Cycle.Proof.SysGen
