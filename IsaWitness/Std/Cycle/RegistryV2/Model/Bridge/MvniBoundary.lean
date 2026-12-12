/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Choose
public import IsaWitness.Std.Cycle.RegistryV2.Model.Select
public import IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Cycle
namespace Bridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem mvni_query :
    classifyFormAbove 82 0x2f001400#32 =
      some .mvni_advsimd_aarch64_instrs_vector_logical := by
  rfl

/-- The query and actual source rank may disagree at an arbitrary floor.
The V1 floor requirement rules out exactly this entry SEE for MVNI. -/
theorem mvni_boundary (real : Type) [SailReal real] :
    classifyFormAbove 82 0x2f001400#32 =
      some .mvni_advsimd_aarch64_instrs_vector_logical ∧
    (choose real 0x2f001400#32 82 (select 0x2f001400#32)).map Prod.fst = some 83 ∧
    Form.mvni_advsimd_aarch64_instrs_vector_logical.seeIndex = 84 ∧
    Form.mvni_advsimd_aarch64_instrs_vector_logical.seeFloor = some 83 ∧
    (choose real 0x2f001400#32 83 (select 0x2f001400#32)).map Prod.fst = some 84 :=
  ⟨mvni_query, rfl, rfl, rfl, rfl⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
