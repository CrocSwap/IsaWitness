/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.SveV1.M
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.CycleExplicitV3Compat

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.Leak
set_option autoImplicit false

/-- The actual V3 projection preserves address, width, direction and order for SVE bytes. -/
theorem actualTrace : TraceFacts dataVATraceV3 where
  append := dataVATraceV3_append
  bytes := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change dataVATraceV3 ([a.event] ++ xs.map ByteAccess.event) = _
      rw [dataVATraceV3_append, ih]
      cases a with
      | mk va pa byte store stream tag => cases store <;> rfl

end IsaWitness.Std.SveV1
