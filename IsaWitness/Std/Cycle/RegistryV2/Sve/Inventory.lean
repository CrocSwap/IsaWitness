/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Install

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

/-- Standalone snapshot. Only the eight registered roots are enabled. -/
noncomputable def inventory : Snapshot (fun k : Key model => Entry k) Empty :=
  install (fun _ => none) bundle

end Sve

end
end IsaWitness.Std.RegistryV2
