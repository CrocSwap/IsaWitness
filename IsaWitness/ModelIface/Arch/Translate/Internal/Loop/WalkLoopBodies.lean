/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import ArmFull
import IsaWitness.ModelIface.Core.Tools.WalkLoops
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
namespace IsaWitness.Std.Translate.Loop.WalkLoopBodies
expose_walk_loops ArmFull.Functions.AArch64_S1Walk as s1
expose_walk_loops ArmFull.Functions.AArch64_S2Walk as s2
end IsaWitness.Std.Translate.Loop.WalkLoopBodies
