/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1

public section

/-! [X] (D886/D899, Release input) The signed card fact C1 `IdRegMrsTrap`, proved by
`Step.Fetch.Internal.ArchFactsProof.C1` over `StepFacts`. Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.C1
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem idRegMrsTrap : IsaWitness.Std.ArchFacts.IdRegMrsTrap :=
  IsaWitness.Std.ArchFacts.idRegMrsTrap

end IsaWitness.Export.C1
