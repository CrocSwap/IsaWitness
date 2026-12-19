/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
import Sail.AbstractRealRat

public section
namespace IsaWitness.ModelIface.Core.Export

/-- The exact rational implementation supplies a carrier for a concrete Sail run. -/
theorem realCarrier : ∃ R : Type, Nonempty (Sail.SailReal R) :=
  ⟨Rat, ⟨inferInstance⟩⟩

end IsaWitness.ModelIface.Core.Export
