/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 step 4 (memory and tags): every run of `AArch64_TakeException` (any result) keeps memory and
  tags. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option maxHeartbeats 4000000
omit hMF in
def memTags (s : State) := (s.mem, s.tags)
source_projection_frame takeException_memTags : fun (el : BitVec 2) (rec : ExceptionRecord) (ret :
    BitVec 64) (off : Int) =>
  AArch64_TakeException el rec ret off using memTags
end IsaWitness.Std.Exception
