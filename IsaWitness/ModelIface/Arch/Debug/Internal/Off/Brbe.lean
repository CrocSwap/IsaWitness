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

/-! # Debug/profiling off: `BRBEBranch` is quiet (O1, `brbeBranch`): it writes only
  `__last_branch_valid`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 2000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.contracts "IsaWitness.Std.Debug.Off.brbe_contract" in
drive_interface brbe_native, brbe_eq, brbe_spec : fun (s : State)
    (h : Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false)
    (bt : BranchType) (c : Bool) (tgt : BitVec 64) => BRBEBranch bt c tgt s

theorem brbe_quiet (s : State) (h : Off s) (bt : BranchType) (c : Bool) (tgt : BitVec 64) :
    Quiet (BRBEBranch bt c tgt) s () := by
  have hr := brbe_spec s h.brbeOff bt c tgt
  off_quiet hr keep CsAuto.ArmFull.Functions.BRBEBranch bt c tgt

end IsaWitness.Std.Debug.Off
