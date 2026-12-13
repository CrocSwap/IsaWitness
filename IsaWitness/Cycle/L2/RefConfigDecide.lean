/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.RefConfigR1

/-! Cycle private: the `Decidable` instance for `RefConfig.Matches`, moved out of the foundational
`Cycle.Interface.RefConfigR1` (C7, D747; the signed statement text is unchanged). Its user is the
SatValid decide at `RefConfig.R1`. -/

@[expose] public section
open IsaWitness.Chip IsaWitness.ModelIface.Model
namespace IsaWitness.Cycle.L2

instance (R : RefConfig) (c : CoreProfile) (dflt : Bool) : Decidable (R.Matches c dflt) := by
  unfold RefConfig.Matches; exact inferInstance

end IsaWitness.Cycle.L2
end
