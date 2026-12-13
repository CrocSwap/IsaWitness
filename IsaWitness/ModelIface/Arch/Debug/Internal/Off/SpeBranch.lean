/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S09P02

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # Debug/profiling off: `SPEBranch` is quiet (O1, `speBranch`). It draws before the SPE query, so
the contract
is taken at a `Same` state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 2000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.contracts "IsaWitness.Std.Debug.Off.spe_contract" in
drive_interface speBranch_native, speBranch_eq, speBranch_spec : fun (s : State)
    (h : Answers (StatisticalProfilingEnabled ()) s false)
    (tg : BitVec 64) (bt : BranchType) (c tk : Bool) => SPEBranch tg bt c tk s

set_option maxHeartbeats 2000000 in
theorem speBranch_quiet (s : State) (h : Off s) (tg : BitVec 64) (bt : BranchType) (c tk : Bool) :
    Quiet (SPEBranch tg bt c tk) s () := by
  have hr := speBranch_spec s h.speOff tg bt c tk
  off_quiet hr keep CsAuto.ArmFull.Functions.SPEBranch tg bt c tk

end IsaWitness.Std.Debug.Off
