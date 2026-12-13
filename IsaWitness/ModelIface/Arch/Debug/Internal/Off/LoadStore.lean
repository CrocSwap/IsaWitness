/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P05

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # Debug/profiling off: `SPESampleExtendedLoadStore` is quiet (O1, `speSampleExtendedLoadStore`).
It writes the
SPE sample class / subclass / op-type scratch registers unconditionally; all are in `CycleAmbient`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 2000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.emitSplitMax 0 in
drive_interface loadStore_native, loadStore_eq, loadStore_spec : fun (s : State) (ar ex at' : BitVec
    1) (l : Bool) =>
    SPESampleExtendedLoadStore ar ex at' l s

set_option maxHeartbeats 2000000 in
theorem loadStore_quiet (s : State) (ar ex at' : BitVec 1) (l : Bool) :
    Quiet (SPESampleExtendedLoadStore ar ex at' l) s () := by
  have hr := loadStore_spec s ar ex at' l
  off_quiet hr keep CsAuto.ArmFull.Functions.SPESampleExtendedLoadStore ar ex at' l

end IsaWitness.Std.Debug.Off
