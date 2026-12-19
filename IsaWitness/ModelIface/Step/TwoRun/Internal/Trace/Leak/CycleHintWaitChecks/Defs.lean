/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def waitFrameView (s : IsaWitness.Std.State) : IsaWitness.Std.State :=
  { s with regs := default, choiceOcc := default, choiceState := (default :
    IsaWitness.Std.State).choiceState }

end
