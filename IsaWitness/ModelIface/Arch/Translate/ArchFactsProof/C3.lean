/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Read
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared

/-! # C3 -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts

/-- **C3.** -/
theorem walkUpdatePreservesEl0Read : WalkUpdatePreservesEl0Read :=
  walkUpdatePreservesEl0Read_of cfgAtSharedWalkControls

end IsaWitness.Std.ArchFacts
