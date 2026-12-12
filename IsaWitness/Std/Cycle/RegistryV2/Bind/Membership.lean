/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.AllForms.Defs
public import IsaWitness.Std.Base.Inventory.Enum
import all IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Base.Inventory.Enum.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle
namespace Bind

set_option maxRecDepth 8192

private theorem order : allForms.map Form.ctorIdx = List.range Form.count := by
  decide +kernel

theorem mem_domain (f : Form) : f ∈ allForms := by
  have h : f.ctorIdx ∈ allForms.map Form.ctorIdx :=
    order ▸ List.mem_range.2 (Form.ctorIdx_lt f)
  obtain ⟨g, hg, he⟩ := List.mem_map.1 h
  have hgf : g = f := by rw [← Form.ofNat_ctorIdx g, he, Form.ofNat_ctorIdx]
  exact hgf ▸ hg

end Bind

end
end IsaWitness.Std.RegistryV2
