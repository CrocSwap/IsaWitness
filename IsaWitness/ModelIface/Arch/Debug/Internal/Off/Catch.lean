/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Catch
import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Catch
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S12P00

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # Debug/profiling off: `CheckExceptionCatch true` is quiet (O3). With `EDECCR = 0` no exception
catch is armed,
whether or not halting is allowed, so the halt branch is dead. The remaining error leaves
(level-dependent model
assertions and `Unreachable ()` for an invalid security-state encoding) are outside `UserCtx`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 1000000 in
drive_interface edeccrRead_native, edeccrRead_eq, edeccrRead_spec : fun (s : State) =>
    EDECCR_read () s

theorem edeccr_zero (s : State) (h : Off s) : edeccrValue s = 0#32 := by
  obtain ⟨t, ht, -⟩ := h.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have he := edeccrRead_spec s
  rw [ht] at he
  exact ((EStateM.Result.ok.inj he).1).symm

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.evalOpaqueCallees "ArmFull.Functions.Halt" in
set_option pilot.emitSplitMax 0 in
drive_interface catch_native, catch_eq, catch_spec : fun (s : State) (hz : edeccrValue s = 0#32)
    (h0 : s.regs.PSTATE.EL = 0#2) (h1 : s.regs.FeatureImpl[1] = false)
    (h2 : s.regs.FeatureImpl[2] = false) (h3 : s.regs.FeatureImpl[3] = false) =>
    CheckExceptionCatch true s

set_option maxHeartbeats 4000000 in
theorem catch_quiet (s : State) (h : Off s) (hu : UserCtx s) : Quiet (CheckExceptionCatch true) s ()
    := by
  have hz := edeccr_zero s h
  -- feature bits by index (AArch32 EL1 / EL2 / EL3 are 1 / 2 / 3)
  have h1 : s.regs.FeatureImpl[1] = false := hu.noAArch32Above.1
  have h2 : s.regs.FeatureImpl[2] = false := hu.noAArch32Above.2.1
  have h3 : s.regs.FeatureImpl[3] = false := hu.noAArch32Above.2.2
  have hr := catch_spec s hz hu.el0 h1 h2 h3
  off_quiet_tree hr keep CsAuto.ArmFull.Functions.CheckExceptionCatch true
  all_goals (exfalso; clear hr; have hs := sec_bits s hu.securityEncoding
             cases h7 : s.regs.FeatureImpl[7] <;> simp_all)

/-- O3. -/
theorem catchOff : CatchOffStmt := fun s h hu => catch_quiet s h hu

end IsaWitness.Std.Debug.Off
