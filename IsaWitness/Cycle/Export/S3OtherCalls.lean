/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Cycle.Proof.S3V2.OtherCalls

/-!
# [X] S3 V2 `otherCalls_gap` export (D983)

Exports `OtherCalls.otherCalls_gap_proved` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3OtherCalls
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.OtherCalls

public section

theorem otherCalls_gap (canon : InventoryWitnesses)
    (hSub : OtherCallsSubDispatchers canon) :
    S3V2F.otherCalls_gap canon :=
  otherCalls_gap_proved canon hSub

end

end IsaWitness.Export.S3OtherCalls
