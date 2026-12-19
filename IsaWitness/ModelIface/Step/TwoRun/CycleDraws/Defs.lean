/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- The request `cycleDraws` returns: every `take_*` set, `iesb_req` drawn at site 7640. -/
def cycleReq (cs : oracleChoiceSource.α) : InterruptReq :=
  { take_SE := true, take_vSE := true, take_IRQ := true, take_vIRQ := true, take_FIQ := true,
    take_vFIQ := true,
    iesb_req := oracleChoiceSource.chooseAt Primitive.bool ((ChoiceLabel.site 7640).child 6) cs }

end IsaWitness.ModelIface.Step.TwoRun
