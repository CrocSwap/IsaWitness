/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLane

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.LdstKit
namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

abbrev dbl : StructureSize := ⟨true, .double⟩

end IsaWitness.Cycle.Proof.User.Lanes
