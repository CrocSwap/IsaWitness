/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.CycleStmt
import IsaWitness.ModelIface.Step.Internal.BtypeNextEnd

/-!
# `Step.Export.BtypeNextEnd`: `userEnd` returns only with `BTypeNext = 0` (D1960)

Export of `Step.Internal.BtypeNextEnd` without the internal module (or model tooling) in the public
import cone.
-/

@[expose] public section
namespace IsaWitness.ModelIface.Step.Export.BtypeNextEnd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

/-- `userEnd` returns only with `BTypeNext = 0`: it writes `BTypeNext := 0` and nothing after the
write touches `BTypeNext`. -/
theorem userEnd_ok_btypeNext {u t : State} (h : userEnd u = .ok () t) :
    Register.BTypeNext.get t.regs = 0#2 :=
  IsaWitness.ModelIface.Step.BtypeNextEnd.userEnd_ok_btypeNext h

end IsaWitness.ModelIface.Step.Export.BtypeNextEnd
