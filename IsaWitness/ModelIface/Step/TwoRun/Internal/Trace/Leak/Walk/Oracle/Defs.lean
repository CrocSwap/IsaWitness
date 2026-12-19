/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Retain exactly the PSTATE fields constrained by UserContentRegsEq. -/
def publicPstate (p : ProcState) : ProcState :=
  { p with N := 0#1, Z := 0#1, C := 0#1, V := 0#1, TCO := 0#1, DIT := 0#1, SSBS := 0#1 }

end
