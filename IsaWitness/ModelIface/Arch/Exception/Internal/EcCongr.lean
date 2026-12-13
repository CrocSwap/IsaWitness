/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Exception.Internal.Entry
public import IsaWitness.ModelIface.Core.Tools.ReadCongr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! `AArch64_ExceptionClass` as a driven tree, and its read congruence: the class only depends on
PSTATE.{EL, nRW},
FeatureImpl and `__ThisInstrEnc` (for the E1 ESR clause). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
drive_interface ec_native, ec_eq, ec_spec : fun (s : State) (x : Exception) (el : BitVec 2) =>
    AArch64_ExceptionClass x el s
read_congr ec_congr : ec_spec
end IsaWitness.Std.Exception
