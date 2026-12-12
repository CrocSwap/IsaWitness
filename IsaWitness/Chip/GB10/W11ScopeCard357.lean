/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.L1ExceptionEntry

namespace IsaWitness.Chip.GB10

/-- D357 scope disclosure for the versioned W11 bound. -/
public def releaseL1Card357 : IsaWitness.Std.L1.Card :=
  { releaseL1Card with
    cycle := releaseL1Card.cycle ++ [
      ⟨"SCOPE (D357): PMXEVCNTR_EL0 MRS out of scope per program (Sail assert on SEL=31 without FEAT_FGT). " ++
        "LandScopeQ357 excludes op0=3, op1=3, CRn=9, CRm=13, op2=2 for every Rt.", none⟩] }

end IsaWitness.Chip.GB10
