/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.ReadPlanCore
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.MemReadPair` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.MemReadPair`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 800000


end IsaWitness.Std.Mem.Store
