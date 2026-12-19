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
theorem q_s1en (r : Regime) : Keep (AArch64_S1Enabled r AccessType.AccessType_GPR) := by
  unfold AArch64_S1Enabled
  level_route

theorem q_rme : Keep (HaveRME ()) := by
  unfold HaveRME
  level_route

theorem q_tg (tg : TGx) : Keep (AArch64_HaveS1TG tg) := by
  unfold AArch64_HaveS1TG
  level_route

theorem q_poe (r : Regime) (nv : BitVec 1) : Keep (AArch64_S1E0POEnabled r nv) := by
  unfold AArch64_S1E0POEnabled
  level_route

theorem q_mintx (r : Regime) (a b : BitVec 1) (tg : TGx) : Keep (AArch64_S1MinTxSZ r a b tg) := by
  unfold AArch64_S1MinTxSZ
  level_route

theorem q_maxtx (tg : TGx) : Keep (AArch64_MaxTxSZ tg) := by
  unfold AArch64_MaxTxSZ
  level_route

theorem q_resmair (b : BitVec 8) : Keep (S1ConstrainUnpredictableRESMAIR b true) := by
  unfold S1ConstrainUnpredictableRESMAIR
  level_route

end IsaWitness.Std.Leak.AtEL
