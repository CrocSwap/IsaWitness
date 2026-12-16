/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Conditions

/-!
# [X] Named S3 configuration conditions (export)

Wires `Cycle.Interface.S3.Conditions` into the shipped cone. `S3HypG.el3` shows that the S3
hypotheses carry `CC-S3-EL3`: it is their `nonSecure` field.
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3Conditions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

public section

/-- The S3 hypotheses carry `CC-S3-EL3` (their `nonSecure` field). -/
theorem S3HypG.el3 {canon inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypG canon inv s c acc) : S3NonSecureEL3 s.regs :=
  H.nonSecure

end

end IsaWitness.Export.S3Conditions
