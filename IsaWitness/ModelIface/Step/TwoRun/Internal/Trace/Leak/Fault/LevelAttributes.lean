/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelLeaves
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelLeaves
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
    IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000
set_option Elab.async false
theorem q_epd (r : Regime) (va : BitVec 64) : Keep (AArch64_S1EPD r va) := by
  unfold AArch64_S1EPD
  level_route

theorem q_ttbr (va : BitVec 64) : Keep (AArch64_S1TTBR .Regime_EL20 va) := by
  unfold AArch64_S1TTBR
  level_route

theorem q_lpa : Keep (Have52BitPAExt ()) := by
  unfold Have52BitPAExt
  level_route

theorem q_pamax : Keep (AArch64_PAMax ()) := by
  unfold AArch64_PAMax
  level_route

theorem q_pasize (a : BitVec 1) (ps : BitVec 3) (tg : TGx) : Keep
    (AArch64_PhysicalAddressSize a ps tg) :=
  by
  unfold AArch64_PhysicalAddressSize
  level_route

theorem q_dc (r : Regime) : Keep (AArch64_S1DCacheEnabled r) := by
  unfold AArch64_S1DCacheEnabled
  level_route

theorem q_ic (r : Regime) : Keep (AArch64_S1ICacheEnabled r) := by
  unfold AArch64_S1ICacheEnabled
  level_route

theorem q_impdef : Keep (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") := by
  unfold __IMPDEF_boolean
  level_route

theorem q_nt (x : BitVec 64) : Keep (AArch64_BlocknTFaults 0#1 x) := by
  unfold AArch64_BlocknTFaults
  level_route

end IsaWitness.Std.Leak.AtEL
