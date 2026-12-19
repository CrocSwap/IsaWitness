/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
import Sail.AbstractRealRat

public section
namespace IsaWitness.ModelIface.Core.Export

/-- Carrier and arithmetic laws for concrete instruction witnesses. -/
theorem lawfulReal : ∃ R : Type, Exists fun [Sail.SailReal R] => Sail.SailReal.Laws R :=
  ⟨Rat, inferInstance, inferInstance⟩

end IsaWitness.ModelIface.Core.Export
