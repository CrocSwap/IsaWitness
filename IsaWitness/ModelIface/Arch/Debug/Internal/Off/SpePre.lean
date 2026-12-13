/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S11P00

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # Debug/profiling off: `SPEPreExecution` is quiet (O2, pre-execution hook). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 2000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.contracts "IsaWitness.Std.Debug.Off.spe_contract" in
drive_interface spePre_native, spePre_eq, spePre_spec : fun (s : State)
    (h : Answers (StatisticalProfilingEnabled ()) s false) => SPEPreExecution () s

theorem spePre_quiet (s : State) (h : Off s) : Quiet (SPEPreExecution ()) s () := by
  have hr := spePre_spec s h.speOff
  off_quiet hr keep CsAuto.ArmFull.Functions.SPEPreExecution ()

end IsaWitness.Std.Debug.Off
