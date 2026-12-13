/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S08P00

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # Debug/profiling off: `SPESetDataVirtualAddress` is quiet (O1, `speSetDataVA`). It writes the
SPE sample address
record and its valid bits unconditionally (both in `CycleAmbient`, v2.4.1). Its error leaves are
model assertions of
`EffectiveTBI`, reachable only outside a user-level AArch64 context, which `UserCtx` excludes. No
`Off` premise is
needed. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.emitSplitMax 0 in
drive_interface setDataVA_native, setDataVA_eq, setDataVA_spec : fun (s : State) (va : BitVec 64)
    (h0 : s.regs.PSTATE.EL = 0#2) (hn : s.regs.PSTATE.nRW = 0#1) (h1 : s.regs.FeatureImpl[1] =
        false)
    (h2 : s.regs.FeatureImpl[2] = false) (h3 : s.regs.FeatureImpl[3] = false) =>
        SPESetDataVirtualAddress va s

set_option maxHeartbeats 4000000 in
theorem setDataVA_quiet (s : State) (hu : UserCtx s) (va : BitVec 64) :
    Quiet (SPESetDataVirtualAddress va) s () := by
  -- feature bits by index (AArch32 EL1 / EL2 / EL3 are 1 / 2 / 3)
  have hr := setDataVA_spec s va hu.el0 hu.aarch64 (hu.noAArch32Above.1 : s.regs.FeatureImpl[1] =
      false)
    (hu.noAArch32Above.2.1 : s.regs.FeatureImpl[2] = false) (hu.noAArch32Above.2.2 :
        s.regs.FeatureImpl[3] = false)
  off_quiet_tree hr keep
      IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.SPESetDataVirtualAddress va

end IsaWitness.Std.Debug.Off
