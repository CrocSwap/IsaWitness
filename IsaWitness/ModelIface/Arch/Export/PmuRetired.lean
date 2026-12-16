/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.PmuRetired
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuRetired

public section
/-! [X] (CT0 O6): exports `ModelIface.Arch.PmuRetired.Facts`, a proved instance (not a model
assumption). -/
set_option autoImplicit false

namespace IsaWitness.Export.PmuRetired

instance facts [IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.PmuRetired.Facts where
  pmuRetired_eq := IsaWitness.Std.Debug.Off.pmuRetired_eqA

end IsaWitness.Export.PmuRetired
