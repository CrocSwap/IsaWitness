/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.MaintenanceDecode.Plan
import all IsaWitness.Std.UserView.Leak.MaintenanceDecode.Plan
public meta import Lean

/-! # Explicit-name variant of `#maint_decode_slice` (decision 129)

`#maint_decode_names holds pfx [f₁, f₂, …] by tac` proves the same per-function lemmas `pfx.fᵢ` as
`#maint_decode_slice`, for an explicit list of cone functions instead of an index range of the cone order.
The generated level modules list one call-depth level of the maintenance-free A64 decode cone each, so the
lemmas of a level need only lemmas of lower levels, and a wide level splits into parallel modules. -/

public section
open Lean Elab Command IsaWitness.Std.Kit.Closure
namespace IsaWitness.Std.Leak

elab "#maint_decode_names " holds:ident prefixName:ident " [" names:ident,* "]" " by " tac:tacticSeq : command => do
  let ns := names.getElems.map (·.getId)
  propGenNamesBudgeted m!"maintenance-free A64 decode cone, {ns.size} named functions" ns holds prefixName tac

end IsaWitness.Std.Leak
end
