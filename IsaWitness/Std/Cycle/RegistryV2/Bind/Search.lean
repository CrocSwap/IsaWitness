/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Project
public import IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Defs.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle

/-- All words, before retry. This compares with the V1 classifier only. -/
theorem project_classify {K : Type} (key : Form → K) (w : BitVec 32) :
    firstActive w (-1) (allForms.map (fun f => ⟨key f, 0, matchesForm f⟩)) =
      (classifyForm w).map key := by
  rw [project_initial allForms key matchesForm w]
  rfl

/-- All words at every SEE floor. No reduction over the concrete list. -/
theorem project_above {K : Type} (key : Form → K) (w : BitVec 32) (floor : Int) :
    firstActive w floor (allForms.map (fun f => ⟨key f, f.seeIndex, matchesForm f⟩)) =
      (classifyFormAbove floor w).map key := by
  rw [project_search allForms key Form.seeIndex matchesForm w floor]
  rfl

end
end IsaWitness.Std.RegistryV2
