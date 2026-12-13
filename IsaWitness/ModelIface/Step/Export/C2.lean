/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2

public section

/-! [X] (D856, Release input) The signed card facts C2a `CfgAtControlLocal` and C2b
`TranslationStable`, proved by `Step.Fetch.Internal.ArchFactsProof.{C2a, C2}` (the v10 proofs as
ported by l6-2) over `StepFacts`. Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.C2
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem cfgAtControlLocal : IsaWitness.Std.ArchFacts.CfgAtControlLocal :=
  IsaWitness.Std.ArchFacts.cfgAtControlLocal

theorem translationStable : IsaWitness.Std.ArchFacts.TranslationStable :=
  IsaWitness.Std.ArchFacts.translationStable

end IsaWitness.Export.C2
